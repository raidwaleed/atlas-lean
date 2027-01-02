/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexClawFree
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsHardness
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination

/-!
# CHROMATIC INDEX for claw-free graphs is NP-hard

SAT has a polynomial-time many-one reduction to the problem whether the edges of a claw-free graph
can be colored with a given number of colors so that edges sharing an endpoint get different colors.
It preserves the answer on every bit string, including those that encode no formula.

The hardness result is due to L. Cai and J. A. Ellis, *NP-completeness of edge-colouring some
restricted graphs*, Discrete Applied Mathematics 30 (1991), 15-27,
doi:10.1016/0166-218X(91)90010-T, for line graphs, which are claw-free. It is recorded in Theorem 4
of E. Galby, P. T. Lima, D. Paulusma and B. Ries, *Classifying k-edge colouring for H-free graphs*,
Information Processing Letters 146 (2019), 39-43, doi:10.1016/j.ipl.2019.02.006, and in Table 1 of
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, *Revising Johnson's table for the
21st century*, Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021.
Without the restriction, CHROMATIC INDEX is the open problem [OPEN5] of M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979); the claw-free case appears in Table 1 of D. S. Johnson, *The NP-completeness
column: an ongoing guide*, Journal of Algorithms 6 (1985), 434-451,
doi:10.1016/0196-6774(85)90012-4. This formalisation makes no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree

/-- **SAT reduces to CHROMATIC INDEX for claw-free graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Ellis (1991); Galby, Lima, Paulusma and Ries
(2019), Theorem 4; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_chromaticIndexClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticIndexClawFreeDec :=
  ChromaticIndexLineGraphs.satDec_polyManyOneRed_of_lineGraph fun i ⟨hw, hK, _, H, ⟨φ⟩⟩ => by
    have hi : WellFormed i := ⟨hw, H.isClawFree_lineGraph.of_isIndContained ⟨φ.toEmbedding⟩, hK⟩
    simp [chromaticIndexClawFreeDec, BitstringEncoding.bitDecode_bitEncode, hi]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree
