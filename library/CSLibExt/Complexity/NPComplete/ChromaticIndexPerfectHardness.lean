/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHROMATIC INDEX for perfect graphs is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal
of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "Perfect", column
"ChrInd": "O?", apparently open in 1985); L. Cai and J. A. Ellis, "NP-completeness of
edge-colouring some restricted graphs", Discrete Applied Mathematics 30 (1991), 15-27,
doi:10.1016/0166-218X(91)90010-T (NP-complete for regular comparability graphs, which are perfect;
see `ChromaticIndexRegularComparabilityWanted`); C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki
and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323
(2022), doi:10.1016/j.dam.2021.05.021.
-/
module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexPerfectDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Internal.TriangleReplacement

/-!
# SAT reduces to CHROMATIC INDEX for perfect graphs

This module proves `satDec_polyManyOneRed_chromaticIndexPerfect`: SAT has a polynomial-time
many-one reduction to CHROMATIC INDEX for perfect graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode)
open Internal.TriangleReplacement

/-- **SAT reduces to CHROMATIC INDEX for perfect graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1985), Table 1; Cai and
Ellis (1991). -/
public theorem satDec_polyManyOneRed_chromaticIndexPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticIndexPerfectDec := by
  refine ChromaticNumberLineGraphs.satDec_polyManyOneRed_of_cubic polyRaw_expand
    (fun n es _ _ hw => ?_) (y := (0, [], 1)) (z := (0, [], 0)) ?_ ?_
  · simp only [chromaticIndexPerfectDec, bitDecode_bitEncode, decide_eq_true_eq]
    rw [expand_feasible_iff hw, and_iff_right]
    exact ⟨expand_wellFormed _, expand_isPerfect hw, Nat.zero_lt_succ 2⟩
  · simp only [chromaticIndexPerfectDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨⟨by simp, by simp⟩, fun s => ?_, Nat.zero_lt_one⟩, [], by simp⟩
    rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty, SimpleGraph.cliqueNum_of_isEmpty]
    rfl
  · simp [chromaticIndexPerfectDec, bitDecode_bitEncode, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect
