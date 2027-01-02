/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KFacilityDispersionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the polynomial-time many-one reduction from SAT to K-FACILITY DISPERSION

* By the theorem there is a polynomial-time many-one map `f` from SAT that preserves the answer on
  every bit string. Its images of a satisfiable formula, of an unsatisfiable formula and of a bit
  string that encodes no formula are respectively yes-, no- and no-instances.
* For the graph with the vertices `0` and `1` and one edge, the matrix has rows `0122`, `1022`,
  `2202` and `2220`. Three facilities with distances at least `2` exist, and four do not.
* For the graph without vertices, the two new vertices are two facilities at distance `2`.
* The fixed instance for input that is no graph instance is malformed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = kFacilityDispersionDec (f x)) ∧
    kFacilityDispersionDec (f (encodeCNF [[(0, true)]])) = true ∧
    kFacilityDispersionDec (f (encodeCNF [[]])) = false ∧
    kFacilityDispersionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kFacilityDispersion
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : matrix [(0, 1)] 4 = [[0, 1, 2, 2], [1, 0, 2, 2], [2, 2, 0, 2], [2, 2, 2, 0]] := by
  decide

example : KFacilityDispersionFeasible (matrix [(0, 1)] 4, 3, 2) ∧
    ¬ KFacilityDispersionFeasible (matrix [(0, 1)] 4, 4, 2) := by
  unfold KFacilityDispersionFeasible
  decide +kernel

example : WellFormed (matrix [] 2, 2, 2) ∧ KFacilityDispersionFeasible (matrix [] 2, 2, 2) :=
  ⟨wellFormed_matrix [] le_rfl le_rfl, by unfold KFacilityDispersionFeasible; decide +kernel⟩

example : ¬ WellFormed bad := bad_rejected

end MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
