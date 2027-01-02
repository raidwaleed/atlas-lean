/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic

public section

namespace WantedExt.TheoryOfComputation.FineGrainedReductionsWanted

open Cslib.Computability.Machines.WordRAM
open scoped NNReal

/-- **Fine-grained reductions.** For problems $A,B$ with conjectured time bounds
$a,b:\mathbb N\to\mathbb R_{\ge 0}$, the first relation, $A\le_{a,b}B$, holds
if for every $\varepsilon>0$ there are $\delta>0$, $C>0$, a threshold
$N\in\mathbb N$, and a finite oracle program with the following property.
On every legal input to $A$, with every correct oracle for $B$ at the caller's
size, the program halts with an admissible answer and makes only legal queries.
If the input length is $n\ge N$, the number of steps is $t$, and the query
lengths in call order are $n_1,\ldots,n_q$, then
$t\le C\,a(n)^{(1-\delta)}$ and
$\sum_{i=1}^{q} b(n_i)^{(1-\varepsilon)}\le C\,a(n)^{(1-\delta)}$.
Only these two bounds are asymptotic. The second relation, $A\equiv_{a,b}B$,
holds exactly when both $A\le_{a,b}B$ and $B\le_{b,a}A$ hold.

A problem relates lists of unsigned words. At size $k$ a list fits if its length
is less than $S(k)$ and every entry is less than $2^{w(k)}$: the first cell
holds the length and the following cells hold the entries. The width assumption
restricts the machine to logarithmic word widths. The capacity assumption
$k<S(k)\le 2^{w(k)}$ leaves at least one scratch cell beyond the encoded input
and makes every cell addressable.

For caller size $k$, an answer $v$ to $u$ is admissible for $P$ if $P(u,v)$
and both lists fit at both $|u|+1$ and $k$. The input $u$ is legal there if
it has an admissible answer. An input $x$ to the reduction has caller size
$k=|x|+1$. A correct oracle chooses an admissible answer to each query legal
at that size. A call costs one step: it reads the length-prefixed query at
address zero, overwrites that prefix with the length-prefixed answer, leaves
registers and cells beyond the answer unchanged, and advances to the next
instruction. Later queries can therefore depend on earlier answers. At halt
the output is the length-prefixed list at address zero.

Source: V. Vassilevska Williams, “On some fine-grained questions in algorithms
and complexity,” Proceedings of the ICM (2018); locations in the author's copy,
§2.2, Definition 2.1. -/
def_wanted fineGrainedReduction (w S : Nat → Nat)
    (_hw : FineGrainedWidth w)
    (_hS : ∀ k, k < S k ∧ S k ≤ 2 ^ w k) :
    let Words := List Nat
    let Problem := Words → Words → Prop
    let Bound := Nat → ℝ≥0
    let Rel := Problem → Bound → Problem → Bound → Prop
    let fits := fun (k : Nat) (v : Words) =>
      v.length < S k ∧ ∀ z ∈ v, z < 2 ^ w k
    let answer := fun (P : Problem) (k : Nat) (u v : Words) =>
      P u v ∧ fits (u.length + 1) u ∧ fits k u ∧
        fits (u.length + 1) v ∧ fits k v
    let legal := fun (P : Problem) (k : Nat) (u : Words) =>
      ∃ v, answer P k u v
    let runs := fun (p : List (Option Instruction)) (f : Words → Words)
        (x y : Words) (t : Nat) (qs : List Words) =>
      let W := w (x.length + 1)
      let M := S (x.length + 1)
      let input : Fin (x.length + 1) → BitVec W :=
        Fin.cases (BitVec.ofNat W x.length) (fun i => BitVec.ofNat W (x.get i))
      let cells := fun s : State W M => (List.ofFn s.mem).map (fun z => z.toNat)
      let count := fun s : State W M => ((cells s).head?).getD 0
      let payload := fun s : State W M => ((cells s).drop 1).take (count s)
      ∃ (states : Fin (t + 1) → State W M) (event : Fin t → Option Words),
        RunsIn [] w S input 0 (states 0) ∧
        (∀ i : Fin t,
          let cur := states i.castSucc
          let nxt := states i.succ
          match p[cur.pc]? with
          | none => False
          | some (some instr) => step instr cur = some nxt ∧ event i = none
          | some none =>
            let u := payload cur
            let v := f u
            let packet := v.length :: v
            count cur < M ∧ v.length < M ∧ (∀ z ∈ v, z < 2 ^ W) ∧
              event i = some u ∧
              nxt = { cur with
                pc := cur.pc + 1
                mem := fun j =>
                  match packet[j.val]? with
                  | some z => BitVec.ofNat W z
                  | none => cur.mem j }) ∧
        p.length ≤ (states (Fin.last t)).pc ∧
        count (states (Fin.last t)) < M ∧
        y = payload (states (Fin.last t)) ∧
        qs = (List.ofFn event).filterMap id
    { r : Rel × Rel //
      (∀ A a B b, r.1 A a B b ↔
        ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ (p : List (Option Instruction)) (C : ℝ) (N : Nat), 0 < C ∧
            ∀ x : Words,
              let k := x.length + 1
              legal A k x → ∀ f : Words → Words,
                (∀ u, legal B k u → answer B k u (f u)) →
                ∃ (t : Nat) (qs : List Words) (y : Words),
                  runs p f x y t qs ∧ answer A k x y ∧ (∀ u ∈ qs, legal B k u) ∧
                    (N ≤ x.length →
                      (t : ℝ) ≤ C * Real.rpow (a x.length : ℝ) (1 - δ) ∧
                      (qs.map (fun u => Real.rpow (b u.length : ℝ) (1 - ε))).sum ≤
                        C * Real.rpow (a x.length : ℝ) (1 - δ))) ∧
      (∀ A a B b, r.2 A a B b ↔ r.1 A a B b ∧ r.1 B b A a) }

end WantedExt.TheoryOfComputation.FineGrainedReductionsWanted
