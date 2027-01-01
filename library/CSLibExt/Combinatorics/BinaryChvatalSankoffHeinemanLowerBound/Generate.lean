/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import Lean

/-!
# Certificate tables from a list of states

`certificate_tables%` turns a list of states, written as a prefix tree, into the packed tables of
the certificate for the Heineman lower bound. While a file is elaborated it recomputes everything
except the states: for each state and each next bit the listed state that follows, the integer
potential and its slack, the networks of row swaps and copies that carry each row to its two
successors, and the masks for exchanged and complemented boundaries. It writes the results as
literal natural numbers. No property of this code is assumed or proved: the kernel checks
`checkValue`, `checkFalse` and `checkTrue` decide whether the tables form a certificate.
-/

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band.Internal

open Lean

public meta section

-- The decoded states: words and difference bits of both boundaries, nearest slot in bit 0.
private structure States where
  kid : Array Nat := #[]
  term : Array Nat := #[]
  aw : Array Nat := #[]
  ap : Array Nat := #[]
  an : Array Nat := #[]
  bw : Array Nat := #[]
  bp : Array Nat := #[]
  bn : Array Nat := #[]
  pos : Nat := 0

-- Read one node of the prefix tree in preorder; the arguments hold the path to it.
private partial def readNode (s : ByteArray) (inb : Bool) (aw ap an bw bp bn : Nat) :
    StateM States Nat := do
  let c := (s.get! (← get).pos).toNat
  let m := if c < 97 then c - 65 else c - 71
  let me ← modifyGet fun t =>
    (t.term.size, { t with
      pos := t.pos + 1
      term := t.term.push 0
      kid := ((((t.kid.push 0).push 0).push 0).push 0).push 0 })
  if m.testBit 4 then
    if inb then
      modify fun t => { t with
        term := t.term.set! me (t.aw.size + 1)
        aw := t.aw.push aw
        ap := t.ap.push ap
        an := t.an.push an
        bw := t.bw.push bw
        bp := t.bp.push bp
        bn := t.bn.push bn }
    else
      let c ← readNode s true aw ap an 0 0 0
      modify fun t => { t with kid := t.kid.set! (5*me+4) c }
  for x in [0:4] do
    if m.testBit x then
      let c ← if inb then
          readNode s true aw ap an (bw + ((x/2) <<< bn)) (bp + ((x%2) <<< bn)) (bn+1)
        else readNode s false (aw + ((x/2) <<< an)) (ap + ((x%2) <<< an)) (an+1) 0 0 0
      modify fun t => { t with kid := t.kid.set! (5*me+x) c }
  return me

-- New letter `d` against a boundary: the score gain and the new difference bits.
private def stepBits (d w p n : Nat) : Nat × Nat := Id.run do
  let mut u := 0
  let mut r := 0
  let mut k := n
  while k > 0 do
    k := k - 1
    let q := (p >>> k) &&& 1
    let h := if q == 0 && (u == 1 || (w >>> k) &&& 1 == d) then 1 else 0
    if (q == 1 || h == 1) && u == 0 then r := r + (1 <<< k)
    u := h
  return (u, r)

-- Longest listed second boundary after the trie node `x`; result `(state+1, length)`.
private def deepest (kid term : Array Nat) (x f w p n : Nat) : Nat × Nat := Id.run do
  let mut x := x
  let mut best := term[x]!
  let mut len := 0
  let mut k := 0
  while k < n do
    x := kid[5*x + 2*(((w >>> k) &&& 1) ^^^ f) + ((p >>> k) &&& 1)]!
    if x == 0 then break
    k := k + 1
    let t := term[x]!
    if t != 0 then
      best := t
      len := k
  return (best, len)

-- Maximal listed cuts of a pair, pushed as `4 * state + 2 * swapped + complemented`.
private def cuts (kid term : Array Nat) (sw w p n w' p' n' : Nat) (out : Array Nat) :
    Array Nat := Id.run do
  let mut out := out
  let mut lens : Array Nat := #[]
  let mut x := 0
  let f := w &&& 1
  for i in [0:n+1] do
    if i > 0 then
      x := kid[5*x + 2*(((w >>> (i-1)) &&& 1) ^^^ f) + ((p >>> (i-1)) &&& 1)]!
      if x == 0 then break
    let y := kid[5*x+4]!
    if y != 0 then
      let g := if i == 0 then w' &&& 1 else f
      let (t, l) := deepest kid term y g w' p' n'
      if t != 0 then
        while lens.size > 0 && lens.back! ≤ l do
          lens := lens.pop
          out := out.pop
        lens := lens.push l
        out := out.push (4*(t-1) + 2*sw + g)
  return out

-- For each state and next letter, the score gain and the chosen successor; for each state, the
-- potential and the slack in its inequality.
private structure Moves where
  gain : Array Nat
  tgt : Array Nat
  val : Array Nat
  slack : Array Nat

-- Value iteration for the potential, which is then rounded down to units of `2 ^ (-16)` and lowered
-- until the inequality with `51949` holds.
private def solve (t : States) (rounds : Nat) : Moves := Id.run do
  let N := t.aw.size
  let mut gain := Array.mkEmpty (2*N)
  let mut cand := Array.mkEmpty (8*N)
  let mut start := (Array.mkEmpty (2*N+1)).push 0
  for s in [0:N] do
    let w := t.aw[s]!
    let p := t.ap[s]!
    let n := t.an[s]!
    let w1 := t.bw[s]!
    let p1 := t.bp[s]!
    let n1 := t.bn[s]!
    for d in [0:2] do
      let (h, r) := stepBits d w p n
      gain := gain.push h
      let w2 := 2*w1+d
      let p2 := 2*p1+h
      cand := cuts t.kid t.term 0 w r n w2 p2 (n1+1) cand
      cand := cuts t.kid t.term 1 w2 p2 (n1+1) w r n cand
      start := start.push cand.size
  let one := 2^32
  let mut v := Array.replicate N 0
  let mut best := Array.replicate (2*N) 0
  for it in [0:rounds] do
    let mut v' := Array.mkEmpty N
    if it < 30 || it % 10 == 0 then
      let mut lo := 0
      for i in [0:2*N] do
        let hi := start[i+1]!
        let mut c := cand[lo]!
        let mut m := v[c/4]!
        for j in [lo+1:hi] do
          let c1 := cand[j]!
          let m1 := v[c1/4]!
          if m1 > m then
            m := m1
            c := c1
        lo := hi
        best := best.set! i c
    for s in [0:N] do
      v' := v'.push ((v[best[2*s]!/4]! + v[best[2*s+1]!/4]! +
        one * (gain[2*s]! + gain[2*s+1]!)) / 2)
    v := v'
  let low := v.foldl Nat.min v[0]!
  let mut u := v.map fun x => (x - low) >>> 16
  let mut changed := true
  let mut k := 0
  while changed && k < 200 do
    changed := false
    k := k + 1
    for s in [0:N] do
      let z := (u[best[2*s]!/4]! + u[best[2*s+1]!/4]! +
        65536 * (gain[2*s]! + gain[2*s+1]!) - 51949) / 2
      if z < u[s]! then
        u := u.set! s z
        changed := true
  let mut slack := Array.mkEmpty N
  for s in [0:N] do
    slack := slack.push (u[best[2*s]!/4]! + u[best[2*s+1]!/4]! + 65536 * (gain[2*s]! + gain[2*s+1]!)
      - 51949 - 2 * u[s]!)
  return { gain := gain, tgt := best, val := u, slack := slack }

-- Pack `size` bits (a power of two, at least 32) into a natural number.
private partial def pack (size : Nat) (f : Nat → Bool) : Nat :=
  let rec go (lo len : Nat) : Nat :=
    if len ≤ 32 then Id.run do
      let mut r := 0
      let mut k := len
      while k > 0 do
        k := k - 1
        r := 2*r + (if f (lo+k) then 1 else 0)
      return r
    else go lo (len/2) + (go (lo+len/2) (len/2) <<< (len/2))
  go 0 size

-- Distance, mask and whether both ends move, as in the gates of the proof.
private abbrev Gate := Nat × Nat × Bool

-- A Beneš network for the permutation sending output `i` to input `p[i]`, on `2^n` positions.
private def benes (n : Nat) (p : Array Nat) : List Gate := Id.run do
  let M := 2^n
  let mut p := p
  let mut outs : List Gate := []
  let mut ins : List Gate := []
  for l in [0:n-1] do
    let b := 2^l
    let mut q := Array.replicate M 0
    for o in [0:M] do q := q.set! p[o]! o
    let mut c : Array Nat := Array.replicate M 2
    for o in [0:M] do
      let mut x := o
      while c[x]! == 2 do
        c := c.set! x 0
        let y := q[p[x]! ^^^ b]!
        c := c.set! y 1
        x := y ^^^ b
    let c' := c
    let q' := q
    outs := (b, pack M (fun o => o &&& b == 0 && c'[o]! == 1), true) :: outs
    ins := (b, pack M (fun i => i &&& b == 0 && c'[q'[i]!]! == 1), true) :: ins
    let mut r := Array.replicate M 0
    for o in [0:M] do
      let e := c[o]!
      let i := p[o]!
      r := r.set! (o - (o &&& b) + e*b) (i - (i &&& b) + e*b)
    p := r
  let b := 2^(n-1)
  let p' := p
  return outs.reverse ++ (b, pack M (fun o => o &&& b == 0 && p'[o]! != o), true) :: ins

-- Network that puts at each output `i < N` the input `t i`: a permutation brings every input in use
-- to the start of a run as long as its number of outputs, copies fill the runs, and a second
-- permutation moves them to the outputs.
private def network (n N : Nat) (t : Nat → Nat) : List Gate := Id.run do
  let M := 2^n
  let mut cnt := Array.replicate M 0
  for i in [0:N] do cnt := cnt.modify (t i) (· + 1)
  let mut start := Array.replicate M 0
  let mut used := 0
  let mut top := 0
  let mut p1 := Array.replicate M M
  for s in [0:M] do
    let c := cnt[s]!
    if c > 0 then
      start := start.set! s used
      p1 := p1.set! used s
      used := used + c
      top := Nat.max top c
  let mut next := 0
  for s in [0:M] do
    if cnt[s]! == 0 then
      while p1[next]! != M do next := next + 1
      p1 := p1.set! next s
  -- Position `start s + r` is `off = r` places into the run of input `s`, with `run` places left.
  let mut off := Array.replicate M 0
  let mut run := Array.replicate M 0
  for s in [0:M] do
    for r in [0:cnt[s]!] do
      off := off.set! (start[s]! + r) r
      run := run.set! (start[s]! + r) (cnt[s]! - r)
  let off' := off
  let run' := run
  let mut copies : List Gate := []
  let mut d := 1
  while d < top do
    let d' := d
    copies := (d, pack M (fun i => off'[i]! < d' && run'[i]! > d'), false) :: copies
    d := 2*d
  let mut nxt := start
  let mut p2 := Array.mkEmpty M
  for i in [0:N] do
    let s := t i
    p2 := p2.push nxt[s]!
    nxt := nxt.modify s (· + 1)
  for i in [N:M] do p2 := p2.push (used + (i - N))
  return benes n p2 ++ copies ++ benes n p1

private def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) ty x r) (mkApp (mkConst ``List.nil [0]) ty)

private def pairTy (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b

private def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y

/-- The certificate tables for a list of states given as a prefix tree: the slot columns of the two
boundaries, the bits of the potential and of its slack, the two networks, and the masks. -/
scoped elab "certificate_tables%" s:str : term => do
  let input := s.getString.toUTF8
  let (_, t) := (readNode input false 0 0 0 0 0 0).run {}
  unless t.pos == input.size do throwError "the prefix tree does not end with the string"
  let n := 18
  let N := t.aw.size
  let m := solve t 110
  let nat := mkConst ``Nat
  let nat2 := pairTy nat nat
  let mask := pairTy nat (mkConst ``Bool)
  let nats := mkApp (mkConst ``List [0]) nat
  let slots := mkApp (mkConst ``List [0]) (pairTy nat nat2)
  let net := mkApp (mkConst ``List [0]) (pairTy nat mask)
  let col (f : Nat → Bool) : Expr := mkRawNatLit (pack (2^n) fun i => i < N && f i)
  let bits (v : Array Nat) (len : Nat) : Expr :=
    listE nat ((List.range len).map fun k => col fun i => v[i]!.testBit k)
  let side (w p l : Array Nat) : Expr :=
    listE (pairTy nat nat2) <| (List.range (l.foldl Nat.max 0)).map fun k =>
      pairE nat nat2 (col fun i => l[i]! > k)
        (pairE nat nat (col fun i => w[i]!.testBit k) (col fun i => p[i]!.testBit k))
  let path (d : Nat) : Expr :=
    listE (pairTy nat mask) <| (network n N fun i => m.tgt[2*i+d]!/4).map fun (d, x, b) =>
      pairE nat mask (mkRawNatLit d) (pairE nat (mkConst ``Bool) (mkRawNatLit x) (toExpr b))
  let masks := listE nat (col (fun _ => true) :: [0, 1].flatMap fun d =>
    [col fun i => m.tgt[2*i+d]!.testBit 1, col fun i => m.tgt[2*i+d]!.testBit 0])
  let rest := pairTy (pairTy net net) nats
  return pairE (pairTy slots slots) (pairTy (pairTy nats nats) rest)
    (pairE slots slots (side t.aw t.ap t.an) (side t.bw t.bp t.bn))
    (pairE (pairTy nats nats) rest (pairE nats nats (bits m.val 19) (bits m.slack 20))
      (pairE (pairTy net net) nats (pairE net net (path 0) (path 1)) masks))

end

end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band.Internal
