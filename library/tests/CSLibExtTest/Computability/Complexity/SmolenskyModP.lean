/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SmolenskyModP
import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Data.Nat.Prime.Basic

/-!
# Tests for `Cslib.Complexity.Classes.modDec_notMem_ac0Mod`
-/

namespace CSLibExtTest.Computability.Complexity.SmolenskyModP

open Cslib.Complexity.Classes

/-- Positive nonzero test for `(p, q) = (3, 2)`: `MOD_3` is not in `AC0[2]`. -/
theorem mod3_notMem_ac0Mod2 : modDec 3 ∉ AC0Mod 2 :=
  modDec_notMem_ac0Mod Nat.prime_three Nat.prime_two (by decide)

/-- Positive nonzero test for two odd primes `(p, q) = (5, 3)`: `MOD_5` is not in `AC0[3]`. -/
theorem mod5_notMem_ac0Mod3 : modDec 5 ∉ AC0Mod 3 :=
  modDec_notMem_ac0Mod Nat.prime_five Nat.prime_three (by decide)

/-- Negative boundary test when `p ≠ q` is dropped (`p = q = 3`, both prime): `MOD_3` is in
`AC0[3]`, witnessed by a depth-2 family of size `n + 2` that reads all `n` input wires into a
single `mod 3` gate and negates its output. -/
theorem mod3_mem_ac0Mod3 : modDec 3 ∈ AC0Mod 3 := by
  let C (n : ℕ) : List (ACGate n) :=
    (List.ofFn (fun i : Fin n => ACGate.var i)) ++
      [ACGate.modGate 3 (List.range n), ACGate.notGate n]
  refine ⟨2, Polynomial.X + Polynomial.C 2, C, fun n => ?_⟩
  have hlen_vars : (List.ofFn (fun i : Fin n => ACGate.var i)).length = n := List.length_ofFn
  have hlen : (C n).length = n + 2 := by simp [C, hlen_vars]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `WellFormedCircuit (C n)`
    intro j hj a ha
    rw [hlen] at hj
    by_cases hjn : j < n
    · have hget : (C n)[j]'(by omega) = ACGate.var ⟨j, hjn⟩ := by
        simp only [C]
        rw [List.getElem_append_left (by omega)]
        simp
      rw [hget] at ha
      simp [gateInputs] at ha
    · by_cases hjeq : j = n
      · subst j
        have hget : (C n)[n]'(by omega) = ACGate.modGate 3 (List.range n) := by
          simp only [C]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_vars]
        rw [hget] at ha
        simpa [gateInputs] using ha
      · have hj1 : j = n + 1 := by omega
        subst hj1
        have hget : (C n)[n + 1]'(by omega) = ACGate.notGate n := by
          simp only [C]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_vars]
        rw [hget] at ha
        simp only [gateInputs, List.mem_singleton] at ha
        omega
  · -- `ModOnly 3 (C n)`
    intro g hg
    simp only [C, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨i, rfl⟩ | rfl | rfl <;> trivial
  · -- `(C n).length ≤ (X + 2).eval n`
    simp [hlen]
  · -- `circuitDepth (C n) ≤ 2`
    have hvars_depths :
        circuitDepths (List.ofFn (fun i : Fin n => ACGate.var i)) = List.replicate n 0 := by
      have haux : ∀ (l : List (ACGate n)), (∀ g ∈ l, ∃ i, g = ACGate.var i) →
          circuitDepths l = List.replicate l.length 0 := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l g ih =>
          rw [circuitDepths_append_singleton, ih (fun a ha => hl a (List.mem_append_left _ ha))]
          obtain ⟨i, rfl⟩ := hl g (List.mem_append_right _ List.mem_cons_self)
          simp [gateDepthOf, List.replicate_succ']
      rw [haux _ (fun g hg => by
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hg
        exact ⟨i, hi.symm⟩), hlen_vars]
    have hC_eq : C n =
        ((List.ofFn (fun i : Fin n => ACGate.var i)) ++ [ACGate.modGate 3 (List.range n)]) ++
          [ACGate.notGate n] := by
      simp [C, List.append_assoc]
    have hfold_rep : ∀ k : ℕ, (List.replicate k 0).foldr max 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ] using ih
    have hdepths : circuitDepths (C n) = List.replicate n 0 ++ [1, 2] := by
      rw [hC_eq, circuitDepths_append_singleton, circuitDepths_append_singleton, hvars_depths]
      have hmod_d :
          gateDepthOf (List.replicate n 0) (ACGate.modGate (n := n) 3 (List.range n)) = 1 := by
        simp [gateDepthOf, hfold_rep]
      rw [hmod_d]
      have hnot_d :
          gateDepthOf (List.replicate n 0 ++ [1]) (ACGate.notGate (n := n) n) = 2 := by
        simp [gateDepthOf]
      rw [hnot_d, List.append_assoc]
      rfl
    have hle_fold : ∀ l : List ℕ, (∀ a ∈ l, a ≤ 2) → l.foldr max 0 ≤ 2 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
    change (circuitDepths (C n)).foldr max 0 ≤ 2
    rw [hdepths]
    refine hle_fold _ fun a ha => ?_
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ⟨_, rfl⟩ | rfl | rfl <;> omega
  · -- `modDec 3 x = true ↔ (circuitEval (C n) ...).getLast? = some true`
    intro x hx
    let y : Fin n → Bool := fun i => x.getD i.val false
    have hvars_eval :
        circuitEval (List.ofFn (fun i : Fin n => ACGate.var i)) y = List.ofFn y := by
      have haux : ∀ (k : ℕ) (hk : k ≤ n),
          circuitEval
            (List.ofFn fun i : Fin k => ACGate.var ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
            y = List.ofFn (fun i : Fin k => y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
            circuitEval_append_singleton]
          simp only [Fin.val_castSucc]
          rw [ih (Nat.le_of_succ_le hk)]
          rfl
      simpa using haux n le_rfl
    have hC_eq : C n =
        ((List.ofFn (fun i : Fin n => ACGate.var i)) ++ [ACGate.modGate 3 (List.range n)]) ++
          [ACGate.notGate n] := by
      simp [C, List.append_assoc]
    let cnt := ((List.range n).filter fun i => (List.ofFn y).getD i false).length
    have heval : circuitEval (C n) y =
        List.ofFn y ++ [decide (cnt % 3 = 0), !decide (cnt % 3 = 0)] := by
      rw [hC_eq, circuitEval_append_singleton, circuitEval_append_singleton, hvars_eval]
      simp only [gateValue, List.getD_append_right, List.length_ofFn, le_refl, Nat.sub_self,
        List.getD_cons_zero, List.append_assoc, cnt]
      rfl
    have hlast : (circuitEval (C n) y).getLast? = some (!decide (cnt % 3 = 0)) := by
      rw [heval]
      simp
    rw [hlast]
    have hfilter : cnt = (x.filter fun b => b).length := by
      have hof : List.ofFn y = x := by
        refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
        simp only [List.getElem_ofFn, y]
        rw [List.getD_eq_getElem _ _ (by omega)]
      dsimp only [cnt]
      rw [hof]
      have hmap : (List.range n).map (fun i => x.getD i false) = x := by
        refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by omega)]
      have hfl := congrArg (fun l : List Bool => (l.filter fun b => b).length) hmap
      simpa [List.filter_map, Function.comp_def] using hfl
    rw [hfilter]
    unfold modDec
    simp

end CSLibExtTest.Computability.Complexity.SmolenskyModP
