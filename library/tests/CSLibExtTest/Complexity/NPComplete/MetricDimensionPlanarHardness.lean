/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MetricDimensionPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases for the reduction to METRIC DIMENSION on planar graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.MetricDimensionPlanarHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

-- One reduction handles the empty formula, a negative literal, contradictory unit clauses, an
-- empty clause and an undecodable string.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    metricDimensionPlanarDec (f (encodeCNF [])) = true ∧
    metricDimensionPlanarDec (f (encodeCNF [[(0, false)]])) = true ∧
    metricDimensionPlanarDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    metricDimensionPlanarDec (f (encodeCNF [[]])) = false ∧
    metricDimensionPlanarDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_metricDimensionPlanar
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp)
    simpa [ht] using hv [(0, false)] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MetricDimensionPlanarHardness
