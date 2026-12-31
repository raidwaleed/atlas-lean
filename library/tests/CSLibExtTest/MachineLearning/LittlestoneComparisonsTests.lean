/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LittlestoneComparisons

/-!
# Tests for the comparisons of the Natarajan, VC and Littlestone dimensions

* All maps from a two-point set to three labels form a class of multiclass Littlestone dimension
  $2$, below the halving bound $\lfloor \log_2 9 \rfloor = 3$; every class of binary classifiers on
  a two-point set has multiclass Littlestone dimension at most $2$.
* The class of all binary classifiers on two points shatters both points, so its multiclass
  Littlestone dimension is at least $2$, and its VC dimension is at most its optimal mistake bound.
* The empty class shatters no finite set.

No example assumes a hypothesis.
-/

open Cslib.MachineLearning.Littlestone Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.LittlestoneComparisons

/-- The class of all maps from a two-point set to three labels has multiclass Littlestone dimension
$2$. -/
example : multiclassLittlestoneDimension (Set.univ : ConceptClass (Fin 2) (Fin 3)) = 2 := by
  rw [multiclassLittlestoneDimension_univ (show (0 : Fin 3) ≠ 1 by decide)]
  rfl

/-- The halving bound $\lfloor \log_2 3^2 \rfloor$ of the class of all maps from a two-point set to
three labels is larger than the number $2$ of points. -/
example : Fintype.card (Fin 2) < Nat.log 2 (Fintype.card (Fin 2 → Fin 3)) :=
  card_lt_log_card_fun (by simp) (by simp)

/-- Every class of binary classifiers on a two-point set has multiclass Littlestone dimension at
most $2$. -/
example (C : ConceptClass (Fin 2) Bool) : multiclassLittlestoneDimension C ≤ 2 := by
  simpa using multiclassLittlestoneDimension_le_card C

-- The class of all binary classifiers on two points shatters both points.
private theorem setShatters_univ : SetShatters (Set.univ : ConceptClass (Fin 2) Bool)
    ↑(Finset.univ : Finset (Fin 2)) := by
  classical
  intro W' _
  refine ⟨fun x => decide (x ∈ W'), Set.mem_univ _, Set.ext fun x => ?_⟩
  simp

/-- The class of all binary classifiers on a two-point set has multiclass Littlestone dimension at
least $2$, the size of the set, which it shatters. -/
example : (2 : ℕ∞) ≤ multiclassLittlestoneDimension (Set.univ : ConceptClass (Fin 2) Bool) := by
  simpa using card_le_multiclassLittlestoneDimension_of_setShatters setShatters_univ

/-- The VC dimension of the class of all binary classifiers on a two-point set is at most its
optimal mistake bound. -/
example : (vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℕ∞) ≤
    optimalMistakeBound (Set.univ : ConceptClass (Fin 2) Bool) :=
  vcDim_le_optimalMistakeBound _

/-- The empty class of binary classifiers on a two-point set shatters no finite set. -/
example (W : Finset (Fin 2)) : ¬ SetShatters (∅ : ConceptClass (Fin 2) Bool) ↑W := fun h => by
  obtain ⟨f₀, f₁, -, hC⟩ := nShatters_iff_setShatters.2 h
  obtain ⟨c, hc, -⟩ := hC ∅ (Finset.empty_subset _)
  exact hc

end CSLibExtTest.MachineLearning.LittlestoneComparisons
