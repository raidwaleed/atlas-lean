/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FamilyFreeDCJSimilarityDefs

/-!
# FAMILY-FREE DCJ SIMILARITY is NP-hard

The target `satDec_polyManyOneRed_ffdcjSimilarity`: SAT (`Cslib.CookLevin.satDec`) reduces in
polynomial time to the decision version of the family-free DCJ similarity
(`MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity.ffdcjSimilarityDec`) on instances
in which every gene of the first genome has degree at most one and every gene of the second
genome degree at most two in the gene similarity graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity

/-- **NP-hardness of the family-free DCJ similarity.** For genomes $A$ and $B$ over the genes
$\mathcal A$ and $\mathcal B$ and a normalized similarity $\sigma$, the family-free DCJ similarity
problem maximizes the family-free DCJ similarity $s_\sigma(A^M, B^M)$ of a matching $M$ of the gene
similarity graph $GS_\sigma(A, B)$ over its maximal matchings,
$s_{\mathrm{FFDCJ}}(A, B) = \max_{M \in \mathbb M} s_\sigma(A^M, B^M)$. Computing it is NP-hard,
even when every gene of $A$ has degree at most one and every gene of $B$ degree at most two in
$GS_\sigma(A, B)$: SAT reduces in polynomial time to deciding, for such instances with rational
similarities and a rational $k \ge 0$, whether $s_{\mathrm{FFDCJ}}(A, B) \ge k$
(`ffdcjSimilarityDec`); the reduction preserves the decision on every bit string.

Computing $s_{\mathrm{FFDCJ}}$ is read as deciding its lower bounds
$s_{\mathrm{FFDCJ}}(A, B) \ge k$, which any procedure that computes it decides.

Source: as stated on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
public theorem_wanted satDec_polyManyOneRed_ffdcjSimilarity :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec ffdcjSimilarityDec

end MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity
