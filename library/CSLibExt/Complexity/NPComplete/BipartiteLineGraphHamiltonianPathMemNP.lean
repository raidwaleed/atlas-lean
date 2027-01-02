/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuitMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# HAMILTONIAN PATH on line graphs of bipartite graphs belongs to NP

The certificate consists of three lists of naturals: the path, and the left and right endpoint
labels of the bipartite root in vertex order. The verifier checks the layout on all pairs of
path vertices and scans two copies of the path offset by one, padding opposite ends with `n`.
It never loops up to the binary vertex count. A Hamiltonian path bounds that count by twice the
length of the edge list plus one, even for a singleton.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open HamiltonianPathUndirected
open BipartiteLineGraphHamiltonianCircuit (Layout labels_of_root root_of_labels covers)
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw arcRaw arcRaw_eq polyArcRaw)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- Requiring the reverse of every listed pair to be absent also excludes loops.
private def validEdge (x e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
  decide (decodeNat (afterFrame e) < decodeNat (firstFrame x)) &&
  !arcRaw (afterFrame x) (afterFrame e) (firstFrame e)

private def step (x a b : Bits) : Bool :=
  decide (decodeNat a = decodeNat (firstFrame x)) ||
  decide (decodeNat b = decodeNat (firstFrame x)) ||
  arcRaw (afterFrame x) a b || arcRaw (afterFrame x) b a

-- Tables need not be canonical: even a failed lookup defines a natural label.
private def compatible (c b : Bits) : Bool :=
  let a := firstFrame c
  let E := firstFrame (afterFrame c)
  let T := afterFrame (afterFrame c)
  let same (s : Bits) := decide (decodeNat (frameAt a s) = decodeNat (frameAt b s))
  let l := same (firstFrame T)
  let r := same (afterFrame T)
  let eq := decide (decodeNat a = decodeNat b)
  ((l && r) == eq) && ((l || r) == (eq || arcRaw E a b || arcRaw E b a))

private def row (c a : Bits) :=
  allF compatible (delimit a ++ afterFrame c) (firstFrame c)

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let N := firstFrame x
  let E := afterFrame x
  let P := firstFrame q.2
  let T := afterFrame q.2
  (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome &&
  (bitDecode (α := List ℕ) P).isSome && !N.isEmpty && nodupRaw false E && allF validEdge x E &&
  nodupRaw true P && frameCountEq N P && allF (fun n a => decide (decodeNat a < decodeNat n)) N P &&
  all2 step x (delimit N ++ P) (P ++ delimit N) && allF row (delimit P ++ (delimit E ++ T)) P

private theorem polyRow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := F.comp F
  have E := (F.comp A).comp F
  have T := (F.comp A).comp A
  have same {t : Bits → Bits} (h : IsPolyTime t) :=
    polyNatEq (polyFrameAt a h) (polyFrameAt A h)
  have l := same (T.comp F)
  have r := same (T.comp A)
  have eq := polyNatEq a A
  have ok : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine (· == ·) (combine Bool.and l r) eq)
      (combine (· == ·) (combine Bool.or l r)
        (combine Bool.or (combine Bool.or eq (polyArcRaw E a A)) (polyArcRaw E A a)))
  exact polyAllF ok (polyPack A (F.comp A)) (F.comp F)

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := F.comp U
  have Y := A.comp U
  have N := X.comp F
  have E := X.comp A
  have P := Y.comp F
  have hEdges : IsPolyTime fun s => validEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (A.comp F) (F.comp F))
      (polyNatLt (A.comp A) (F.comp F))) (polyNotB (polyArcRaw (F.comp A) (A.comp A) (A.comp F)))
  have hStep : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq (A.comp F) (F.comp F))
      (polyNatEq (A.comp A) (F.comp F))) (polyArcRaw (F.comp A) (A.comp F) (A.comp A)))
      (polyArcRaw (F.comp A) (A.comp A) (A.comp F))
  have inst : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (inst _ X) (polyDecodable_list polyDecodable_nat _ P)
  have g := combine Bool.and (combine Bool.and (combine Bool.and h (polyNotB (N.comp polyIsEmpty)))
    (polyNodupRaw false E)) (polyAllF hEdges X E)
  have path := combine Bool.and (combine Bool.and (combine Bool.and g (polyNodupRaw true P))
    (polyFrameCountEq N P)) (polyAllF (P := fun n a => decide (decodeNat a < decodeNat n))
      (polyNatLt A F) N P)
  have pairs := polyAll2 hStep X (polyPack N P) (polyAppend P (N.comp polyDelimit))
  have rows := polyAllF polyRow (polyPack P (polyPack E (Y.comp A))) P
  refine polyFromRaw (combine Bool.and (combine Bool.and path pairs) rows) ?_
  rintro ⟨x, y⟩
  have enc : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [verify, Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

variable {n : ℕ} {es : Edges} {x P : Bits}

private theorem valid_iff (hx : bitDecode x = some (n, es)) :
    (! (firstFrame x).isEmpty && nodupRaw false (afterFrame x) &&
      allF validEdge x (afterFrame x)) = true ↔ HamiltonianPathUndirected.WellFormed (n, es) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hn' : (firstFrame x).isEmpty = false ↔ 0 < n := by
    rw [← Option.some.inj hn, Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  rw [allF_decode (Q := fun e => decide (e.1 < n) && decide (e.2 < n) &&
    !es.contains (e.2, e.1)) he]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', hn', nodupRaw_pair he, decide_eq_true_eq,
      List.all_eq_true, ← Bool.not_eq_true, List.contains_iff_mem,
      HamiltonianPathUndirected.WellFormed]
    constructor
    · rintro ⟨⟨h, hd⟩, ha⟩
      refine ⟨h, hd, fun e hm => ?_⟩
      obtain ⟨⟨hu, hv⟩, hr⟩ := ha e hm
      exact ⟨hu, hv, fun eq => hr (by rw [show (e.2, e.1) = e from Prod.ext eq.symm eq]; exact hm),
        hr⟩
    · rintro ⟨h, hd, ha⟩
      exact ⟨⟨h, hd⟩, fun e hm => ⟨⟨(ha e hm).1, (ha e hm).2.1⟩, (ha e hm).2.2.2⟩⟩
  · intro t e ht
    obtain ⟨ha, hb⟩ := decode_pair_fields ht
    simp only [validEdge, arcRaw_eq he, Option.some.inj hn, Option.some.inj ha, Option.some.inj hb]

private theorem steps_iff {p : List (Fin n)} (hx : bitDecode x = some (n, es))
    (hw : HamiltonianPathUndirected.WellFormed (n, es)) (hp : bitDecode P = some (p.map Fin.val)) :
    all2 step x (delimit (firstFrame x) ++ P) (P ++ delimit (firstFrame x)) = true ↔
      p.IsChain (Graph (n, es)).Adj := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  let N := firstFrame x
  have dec : bitDecode (delimit N ++ P) = some (n :: p.map Fin.val) ∧
      bitDecode (P ++ delimit N) = some (p.map Fin.val ++ [n]) := by
    rw [decode_list_nat] at hp
    obtain ⟨bs, hb, hmap⟩ := Option.map_eq_some_iff.mp hp
    have hN : decodeNat N = n := Option.some.inj hn
    have hl : delimit N ++ P = ((N :: bs).map delimit).flatten := by
      rw [blocks_decode_sound hb]; rfl
    have hr : P ++ delimit N = ((bs ++ [N]).map delimit).flatten := by
      rw [blocks_decode_sound hb]; simp
    rw [hl, hr, decode_list_nat, decode_list_nat, undelimitBlocks_flatten_delimit,
      undelimitBlocks_flatten_delimit]
    simp [hN, hmap]
  let rel (a b : ℕ) := a = n ∨ b = n ∨ (a, b) ∈ es ∨ (b, a) ∈ es
  rw [all2_decode (Q := fun a b => decide (rel a b)) dec.1 dec.2]
  · have hchain : (n :: p.map Fin.val ++ [n]).IsChain rel ↔ p.IsChain (Graph (n, es)).Adj := by
      rw [List.isChain_append, List.isChain_cons]
      have inside : (p.map Fin.val).IsChain rel ↔ p.IsChain (Graph (n, es)).Adj := by
        rw [List.isChain_map]
        apply List.IsChain.iff
        intro a b
        simp only [rel, a.isLt.ne, b.isLt.ne, false_or, Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj]
        refine ⟨fun h => ⟨?_, h⟩, And.right⟩
        rintro rfl
        exact (hw.2.2 _ (h.elim id id)).2.2.1 rfl
      have left : ∀ a, rel n a := fun _ => .inl rfl
      have right : ∀ a, rel a n := fun _ => .inr (.inl rfl)
      simp [left, right, inside]
    rw [← hchain, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp
  · intro a b i j hi hj
    rw [Bool.eq_iff_iff]
    simp [step, rel, arcRaw_eq he, Option.some.inj hn, Option.some.inj hi, Option.some.inj hj,
      or_assoc]

private def value (t : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) t)

private def labels (t : Bits) (i : ℕ) := (value (firstFrame t) i, value (afterFrame t) i)

private theorem scan_vertices {p : List (Fin n)} (hp : bitDecode P = some (p.map Fin.val))
    (hm : ∀ v, v ∈ p) {f : Bits → Bits → Bool} {c : Bits} {r : ℕ → Prop}
    (hf : ∀ b, f c b = true ↔ r (decodeNat b)) :
    allF f c P = true ↔ ∀ v : Fin n, r v := by
  classical
  rw [allF_decode (Q := fun i => decide (r i)) hp]
  · simp [hm]
  · intro b i hi
    rw [Bool.eq_iff_iff, hf, Option.some.inj hi, decide_eq_true_eq]

private theorem layout_iff {p : List (Fin n)} (hx : bitDecode x = some (n, es))
    (hp : bitDecode P = some (p.map Fin.val)) (hm : ∀ v, v ∈ p) (T : Bits) :
    allF row (delimit P ++ (delimit (afterFrame x) ++ T)) P = true ↔
      Layout (Graph (n, es)) (fun i => labels T i) := by
  let agree (i j : ℕ) :=
    (labels T i = labels T j ↔ i = j) ∧
    ((labels T i).1 = (labels T j).1 ∨ (labels T i).2 = (labels T j).2 ↔
      i = j ∨ (i, j) ∈ es ∨ (j, i) ∈ es)
  have atVal (b s : Bits) : decodeNat (frameAt b s) = value s (decodeNat b) := by
    simp [value, frameAt]
  rw [scan_vertices hp hm (r := fun i => ∀ j : Fin n, agree i j)]
  · unfold Layout
    refine forall_congr' fun u => forall_congr' fun v => ?_
    by_cases huv : u = v
    · subst v; simp [agree]
    simp only [agree, Fin.val_inj, huv, iff_false, false_or, Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, ne_eq, not_false_eq_true, true_and, true_implies]
    exact and_congr_right fun _ => iff_comm
  · intro a
    simp only [row, firstFrame_delimit, afterFrame_delimit]
    apply scan_vertices hp hm (r := agree (decodeNat a))
    intro b
    simp only [compatible, firstFrame_delimit, afterFrame_delimit,
      arcRaw_eq (decode_pair_fields hx).2, atVal, Bool.and_eq_true, beq_iff_eq, agree, labels,
      Prod.mk.injEq]
    rw [Bool.eq_iff_iff, Bool.eq_iff_iff (a := _ || _)]
    simp [or_assoc]

private theorem verify_iff {p : List (Fin n)} (hx : bitDecode x = some (n, es))
    (hp : bitDecode P = some (p.map Fin.val)) (hd : p.Nodup) (hl : p.length = n)
    (hw : HamiltonianPathUndirected.WellFormed (n, es)) (T : Bits) :
    verify (x, delimit P ++ T) = true ↔
      p.IsChain (Graph (n, es)).Adj ∧ Layout (Graph (n, es)) (fun i => labels T i) := by
  have range : allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame x) P = true := by
    rw [allF_decode (Q := fun i => decide (i < n)) hp]
    · simp
    · intro b i h
      rw [Option.some.inj h, Option.some.inj (decode_pair_fields hx).1]
  have h := (valid_iff hx).mpr hw
  simp only [Bool.and_eq_true] at h
  simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hp, Option.isSome_some,
    Bool.and_eq_true, h.1.1, h.1.2, h.2, nodupRaw_nat hp, hd.map Fin.val_injective, decide_true,
    frameCountEq_decode hp, List.length_map, hl, Option.some.inj (decode_pair_fields hx).1,
    range, true_and, steps_iff hx hw hp, layout_iff hx hp (covers hd hl)]

private theorem sound {w : Bits} (hx : bitDecode x = some (n, es)) (h : verify (x, w) = true) :
    WellFormed (n, es) ∧ HamiltonianPathUndirectedFeasible (n, es) := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists, and_assoc] at h
  obtain ⟨-, ⟨l, hp⟩, hpos, he, hv, hd, hl, hb, hs, hr⟩ := h
  have hw := (valid_iff hx).mp (by simp only [Bool.and_eq_true, hpos, he, hv, and_self])
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  rw [nodupRaw_nat hp, decide_eq_true_eq] at hd
  rw [frameCountEq_decode hp, hn, decide_eq_true_eq] at hl
  rw [allF_decode (Q := fun i => decide (i < n)) hp (fun b i hi => by rw [Option.some.inj hi, hn])]
    at hb
  simp only [List.all_eq_true, decide_eq_true_eq] at hb
  let p : List (Fin n) := (l.attachWith (· < n) hb).map fun t => ⟨t.val, t.property⟩
  have ep : p.map Fin.val = l := by simp [p, Function.comp_def]
  have nd := List.Nodup.of_map Fin.val (l := p) (ep.symm ▸ hd)
  have len : p.length = n := by simp [p, hl]
  have hm := covers nd len
  rw [← ep] at hp
  exact ⟨⟨hw, root_of_labels ((layout_iff hx hp hm _).mp hr)⟩, p, nd, len, hm,
    List.isChain_iff_getElem.mp ((steps_iff hx hw hp).mp hs)⟩

private theorem table_value (f : Fin n → ℕ) (i : Fin n) :
    value (bitEncode (List.ofFn f)) i = f i := by
  have hi : decodeNat (encodeNat i.val) < (List.ofFn f).length := by simp
  exact (Option.some.inj (frameAt_decode (bitDecode_bitEncode (List.ofFn f)) hi)).trans (by simp)

private theorem complete (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : HamiltonianPathUndirectedFeasible (n, es)) :
    ∃ w : Bits, w.length ≤ 64 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨p, hd, hl, _, ha⟩ := hf
  have chain : p.IsChain (Graph (n, es)).Adj := List.isChain_iff_getElem.mpr ha
  have len : p.length = n := hl
  have hb : n ≤ 2 * x.length + 1 := by
    have hne := List.ne_nil_of_length_pos (show 0 < p.length by rw [len]; exact hw.1.1)
    have hh : (SimpleGraph.Walk.ofSupport p hne chain).IsHamiltonian := by
      rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq,
        SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport,
        SimpleGraph.Walk.length_ofSupport, len, Fintype.card_fin]
      exact ⟨hd, rfl⟩
    have hv : n ≤ 2 * es.length + 1 := HamiltonianPathBetweenTwoPoints.vertex_bound hh
    exact hv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (decoded_snd_list_length_le hx)) 1)
  obtain ⟨f, layout, bound⟩ := labels_of_root hw.2
  let L := List.ofFn fun i => (f i).1
  let R := List.ofFn fun i => (f i).2
  let T := delimit (bitEncode L) ++ bitEncode R
  refine ⟨delimit (bitEncode (p.map Fin.val)) ++ T, ?_, ?_⟩
  · have size (g : Fin n → ℕ) (hg : ∀ i, g i < n) :
        (bitEncode (List.ofFn g)).length ≤ n * (2 * n + 1) :=
      bounded_nat_list_encode_length_le _ n (by simp) (by simpa using hg)
    have hL : (bitEncode L).length ≤ n * (2 * n + 1) := size _ fun i => (bound i).1
    have hR : (bitEncode R).length ≤ n * (2 * n + 1) := size _ fun i => (bound i).2
    have hP := bounded_nat_list_encode_length_le (p.map Fin.val) n (by simp [len]) (by simp)
    simp only [T, List.length_append, length_delimit]
    nlinarith [Nat.mul_le_mul hb (show 2 * n + 1 ≤ 4 * x.length + 3 by omega)]
  · have eq : (fun i : Fin n => labels T i) = f := by
      funext i
      simp only [labels, T, firstFrame_delimit, afterFrame_delimit, L, R, table_value]
    rw [verify_iff hx (bitDecode_bitEncode _) hd len hw.1, eq]
    exact ⟨chain, layout⟩

/-- **HAMILTONIAN PATH on line graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteLineGraphHamiltonianPath_mem_NP :
    bipartiteLineGraphHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [bipartiteLineGraphHamiltonianPathDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [bipartiteLineGraphHamiltonianPathDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, -, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
