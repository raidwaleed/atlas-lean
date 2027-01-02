/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsHardness
import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityHardness
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness

/-!
# CHROMATIC INDEX for comparability graphs is NP-hard

SAT has a polynomial-time many-one reduction to the problem whether the edges of a given
comparability graph can be colored with a given positive number of colors so that edges sharing an
endpoint get different colors (`satDec_polyManyOneRed_chromaticIndexComparability`). It preserves
the answer on every bit string, including those that encode no formula.

The hardness result is due to L. Cai and J. A. Ellis, *NP-completeness of edge-colouring some
restricted graphs*, Discrete Applied Mathematics 30(1) (1991), 15-27,
doi:10.1016/0166-218X(91)90010-T. C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva,
*Revising Johnson's table for the 21st century*, Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021 (arXiv:2104.14395), Section 2, restate it. This formalisation makes
no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode)

/-- **SAT reduces to CHROMATIC INDEX for comparability graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Ellis (1991); de Figueiredo, de Melo, Sasaki and
Silva (2022). -/
public theorem satDec_polyManyOneRed_chromaticIndexComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticIndexComparabilityDec := by
  classical
  obtain ⟨g, hg, hi⟩ := ChromaticIndexRegularComparability.exists_polyRaw_comparability 3 le_rfl
  refine ChromaticNumberLineGraphs.satDec_polyManyOneRed_of_cubic
    (g := fun i => ((g i).1, (g i).2, 3)) ((hg.comp .fst).pair ((hg.comp .snd).pair (.const 3)))
    (fun n es _ _ hw => ?_) (y := (0, [], 1)) (z := (0, [], 0)) ?_ ?_ <;>
    rw [chromaticIndexComparabilityDec, bitDecode_bitEncode]
  · -- The image of a cubic graph is a comparability graph with the same answer for three colors.
    obtain ⟨h, h'⟩ := hi (n, es)
    have hs : EdgeColoring.WellFormed ((g (n, es)).1, (g (n, es)).2, 3) := (h hw).1.1
    rw [decide_eq_true_eq, EdgeColoring.edgeColoringFeasible_iff_colorable hs,
      and_iff_right ⟨hs, (h hw).2, three_pos⟩]
    exact (and_iff_right (h hw)).symm.trans (h'.trans (and_iff_right hw))
  · exact decide_eq_true ⟨⟨⟨List.nodup_nil, fun e he => (List.not_mem_nil he).elim⟩,
      ⟨(· < ·), inferInstance, fun u => u.elim0⟩, one_pos⟩, [], rfl, by simp, by simp⟩
  · exact decide_eq_false fun h => lt_irrefl 0 h.1.2.2

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability
