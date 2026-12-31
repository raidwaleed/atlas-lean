/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ComparativeContainmentHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the polynomial-time many-one reduction from SAT to COMPARATIVE CONTAINMENT

* By the theorem there is a polynomial-time many-one map `f` from SAT that preserves the answer on
  every bit string. Its images of a satisfiable formula, of an unsatisfiable formula and of a bit
  string that encodes no formula are respectively yes-, no- and no-instances.
* For the edge on `0, 1` with `k = 1`, the test gives both weighted lists and proves feasibility
  using `{0}`.
* For the same graph with `k = 2`, the instance is well formed and infeasible.
* For the graph without vertices and `k = 0`, the test proves feasibility using the empty set.
* The fixed fallback instance is malformed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = comparativeContainmentDec (f x)) ∧
    comparativeContainmentDec (f (encodeCNF [[(0, true)]])) = true ∧
    comparativeContainmentDec (f (encodeCNF [[]])) = false ∧
    comparativeContainmentDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_comparativeContainment
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : instanceOf [(0, 1)] 2 1 =
    (2, [([0, 1], 3), ([1], 3), ([0], 3)], [([0, 1], 5), ([1], 1), ([0], 1), ([], 3)]) := by
  decide

example : ComparativeContainmentFeasible (instanceOf [(0, 1)] 2 1) :=
  ⟨({0} : Finset (Fin 2)), (containingWeight_le_iff (n := 2) {0}).2 ⟨by decide, by decide⟩⟩

example : WellFormed (instanceOf [(0, 1)] 2 2) ∧
    ¬ ComparativeContainmentFeasible (instanceOf [(0, 1)] 2 2) := by
  refine ⟨wellFormed_instanceOf _ _ _, ?_⟩
  rintro ⟨Y, hY⟩
  obtain ⟨h₀, hk⟩ := (containingWeight_le_iff (n := 2) Y).1 hY
  change Finset (Fin 2) at Y
  have hu : Y = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (by simpa using Y.card_le_univ) (by simpa using hk))
  subst hu
  revert h₀
  decide

example : ComparativeContainmentFeasible (instanceOf [] 0 0) :=
  ⟨(∅ : Finset (Fin 0)), (containingWeight_le_iff (n := 0) ∅).2 ⟨by decide, by decide⟩⟩

example : ¬ WellFormed bad := bad_rejected

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
