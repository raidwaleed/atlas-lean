/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeFiveMemNP

/-!
# GRAPH GRUNDY NUMBERING for planar digraphs with in- and out-degrees at most 5: NP membership
tests

The tests reject a star whose centre has six out-neighbours, which breaks the out-degree bound,
and a digraph with a loop, which is malformed, and they extract the verifier that NP membership
provides: it accepts no short certificate for either instance.

The extraction of the verifier follows the last example of
`CSLibExtTest.Complexity.NPComplete.AsymmetricTspMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PlanarGrundyNumberingDegreeFiveMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering (GraphGrundyNumberingInstance)
open MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeFive
open MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded (outDegree)

-- Vertex `0` has the six out-neighbours `1, ..., 6`.
private def star : GraphGrundyNumberingInstance :=
  (7, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])

-- One vertex with a loop.
private def loop : GraphGrundyNumberingInstance := (1, [(0, 0)])

private theorem star_rejected : planarGrundyNumberingDegreeFiveDec (bitEncode star) = false := by
  have h : ¬ WellFormed star := fun h => absurd (h.2.2 ⟨0, by decide⟩).2 (by decide)
  simp [planarGrundyNumberingDegreeFiveDec, bitDecode_bitEncode, h]

private theorem loop_rejected : planarGrundyNumberingDegreeFiveDec (bitEncode loop) = false := by
  have h : ¬ WellFormed loop := fun h => absurd (h.1.2 (0, 0) (by simp [loop])).2.2 (by decide)
  simp [planarGrundyNumberingDegreeFiveDec, bitDecode_bitEncode, h]

example : ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode star).length →
      R (bitEncode star, w) = false) ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode loop).length →
      R (bitEncode loop, w) = false) := by
  obtain ⟨q, R, hR, h⟩ := planarGrundyNumberingDegreeFive_mem_NP
  refine ⟨q, R, hR, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode star, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [star_rejected] at ha
      contradiction
  · cases hr : R (bitEncode loop, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [loop_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.PlanarGrundyNumberingDegreeFiveMemNP
