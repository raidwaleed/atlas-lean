/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WorkListRunningTimeComplete
import Mathlib.Tactic.FinCases

/-!
# Tests for `WorkListRunningTimeComplete`

Positive nonzero instantiation of `running_time` on a 2-node monotone analysis over `Set Unit`
($n = 2$, $h = 1$, $c = 1$, $k = 1$) with a positive-cost `CostedRun`, plus a negative boundary
test showing the bound fails for every constant $C$ if the hypothesis $1 \le k$ is dropped
($k = 0$).
-/

namespace CSLibExtTest.Languages.StaticAnalysis.WorkListRunningTimeComplete

open Cslib.StaticAnalysis.WorkList
open scoped NNReal BigOperators

/-- A 2-node monotone transfer function on `Set Unit`: node 0 becomes `⊤` and node 1 reads
node 0. -/
private def twoNodeF : (Fin 2 → Set Unit) →o (Fin 2 → Set Unit) where
  toFun x i := if i = 0 then Set.univ else x 0
  monotone' x y hxy i := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]; exact hxy 0

private def twoNodeDep : Fin 2 → Finset (Fin 2)
  | ⟨0, _⟩ => {1}
  | ⟨1, _⟩ => ∅

private def unitCost (k : ℝ≥0) : OperationCosts (Fin 2) (Set Unit) where
  bottomInit _ := 1
  emptyTest := 1
  add _ := 1
  remove _ := 1
  constraint _ _ := k
  enumerate _ := 1

private lemma setUnit_chainHeight :
    (Set.univ : Set (Set Unit)).chainHeight (· ≤ ·) = (1 + 1 : ℕ) := by
  have hchain : IsChain (· ≤ ·) (Set.univ : Set (Set Unit)) := by
    intro a _ b _ _
    by_cases ha : () ∈ a
    · right; intro x _; cases x; exact ha
    · left; intro x hx; cases x; exact absurd hx ha
  rw [← Set.encard_eq_chainHeight_of_isChain Set.univ hchain]
  have huniv : (Set.univ : Set (Set Unit)) = {∅, Set.univ} := by
    ext s
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    by_cases hs : () ∈ s
    · right; ext x; cases x; simp [hs]
    · left; ext x; cases x; simp [hs]
  have hne : (∅ : Set Unit) ≠ Set.univ := by
    intro h
    have : () ∈ (∅ : Set Unit) := h ▸ Set.mem_univ ()
    exact this
  rw [huniv, Set.encard_insert_of_notMem (by simp [hne]), Set.encard_singleton]
  rfl

/-- Positive nonzero test: `running_time 1` certifies strong normalization and bounds a concrete
positive-cost `CostedRun` of `twoNodeF` on `Fin 2 → Set Unit`. -/
example :
    ∃ C : ℕ, 0 < C ∧
      Relation.SN (Step twoNodeF twoNodeDep) (⊥, Finset.univ) ∧
      ∃ (s : (Fin 2 → Set Unit) × Finset (Fin 2)) (time : ℝ≥0),
        0 < time ∧
        CostedRun twoNodeF twoNodeDep (unitCost 1) (⊥, Finset.univ) s time ∧
        (∑ i, ((unitCost 1).bottomInit i + (unitCost 1).add i)) + time ≤
          (C : ℝ≥0) * (Fintype.card (Fin 2) : ℝ≥0) * (1 : ℝ≥0) * (1 : ℝ≥0) := by
  obtain ⟨C, hCpos, hbound⟩ := running_time 1
  have hres := hbound (ι := Fin 2) (L := Set Unit) 1 1 twoNodeF twoNodeDep (unitCost 1)
    (by decide) le_rfl le_rfl setUnit_chainHeight
    (fun i j hj x a => by
      have hf : ∀ y k, twoNodeF y k = if k = 0 then Set.univ else y 0 := fun _ _ => rfl
      fin_cases i <;> fin_cases j <;> simp [twoNodeDep, hf] at hj ⊢)
    (fun i => by fin_cases i <;> simp [twoNodeDep])
    (fun j => by fin_cases j <;> decide)
    (fun _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => by simp [unitCost]) (fun _ _ => le_rfl)
  refine ⟨C, hCpos, hres.1, (⊥, Finset.univ), 1, by norm_num, ?_, ?_⟩
  · exact CostedRun.refl (⊥, Finset.univ)
  · simpa using hres.2 (⊥, Finset.univ) 1 (CostedRun.refl (⊥, Finset.univ))

/-- Negative boundary test: dropping only `hk : 1 ≤ k` (setting $k = 0$ with all other hypotheses
of `running_time` satisfied) makes the stated bound fail for every constant $C \in \mathbb{N}$,
since initialization plus the initial emptiness test already has charge $5 > 0 = C \cdot 2 \cdot 1
\cdot 0$. -/
example (C : ℕ) :
    ¬ ((∑ i : Fin 2, ((unitCost 0).bottomInit i + (unitCost 0).add i)) +
        (unitCost 0).emptyTest ≤
      (C : ℝ≥0) * (Fintype.card (Fin 2) : ℝ≥0) * (1 : ℝ≥0) * (0 : ℝ≥0)) := by
  simp [unitCost]

end CSLibExtTest.Languages.StaticAnalysis.WorkListRunningTimeComplete
