/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
public import CSLibExt.Computability.CookLevin
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.HighGirth
import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.LineComplement
import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.ClawFree

/-!
# Hardness of coloring graphs with a forbidden induced subgraph

This is GRAPH COLORING (`CSLibExt.Complexity.NPComplete.GraphColoringDefs`) restricted to
`H`-free graphs. Král', Kratochvíl, Tuza and Woeginger show that for a fixed graph `H` it is
polynomial-time solvable if `H` is an induced subgraph of `P₄` or of `P₁ + P₃`, and
NP-complete otherwise.

Short induced cycles allow a reduction from an existing restricted coloring problem.
For the other obstructions use either claw-free graphs or complements of line graphs.
The choice depends only on the fixed forbidden graph, not on the SAT input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

/-- **SAT reduces to CHROMATIC NUMBER OF `H`-FREE GRAPHS for every graph `H` that is not an
induced subgraph of `P₄` or of `P₁ + P₃`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001). -/
public theorem satDec_polyManyOneRed_chromaticNumberHFreeGraphs {h : ℕ}
    (H : SimpleGraph (Fin h)) (hP₄ : ¬ H.IsIndContained (SimpleGraph.pathGraph 4))
    (hP₁P₃ : ¬ H.IsIndContained (SimpleGraph.pathGraph 1 ⊕g SimpleGraph.pathGraph 3)) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  by_cases ht : (⊤ : SimpleGraph (Fin 3)).IsIndContained H
  · exact shortCycle H (.inl ht)
  by_cases hq : (SimpleGraph.cycleGraph 4).IsIndContained H
  · exact shortCycle H (.inr hq)
  by_cases hp : (SimpleGraph.cycleGraph 5).IsIndContained H
  · exact fiveCycle H hp
  by_cases hs : H.IsClawFree
  · by_cases hc : Crossing H
    · exact ((exceptional H hc hs ht hq hp).elim hP₄ hP₁P₃).elim
    · exact lineComplement H hc
  · exact clawReduction H hs

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
