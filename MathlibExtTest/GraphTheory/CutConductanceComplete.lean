/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.CutConductanceComplete
import Mathlib.Tactic.Linarith

namespace MathlibExt.GraphTheory.CutConductanceCompleteTest

open EndpointMapMultigraph
open WantedExt.GraphTheory.CutConductance

/-- The triangle `K₃` on `Fin 3` with edges `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
private abbrev triangleGraph : FiniteMultigraph where
  Vertex := Fin 3
  Edge := Fin 3
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := ![0, 0, 1]
  end₂ := ![1, 2, 2]

/-- A single vertex with a single self-loop. -/
private abbrev loopGraph : FiniteMultigraph where
  Vertex := Unit
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := id
  end₂ := id

/-- Positive test 1: all four conclusions of `cutConductanceAndDegreePreservingInducedSubgraphs`
hold for the triangle `K₃` on `Fin 3` and the induced pair `S = {0, 1}`. -/
example :
    triangleGraph.degree (0 : Fin 3) =
      ((EndpointMapMultigraph.incident triangleGraph.end₁ triangleGraph.end₂ (0 : Fin 3)
        Finset.univ).card : ℝ) ∧
    (triangleGraph.boundaryDegree ({0, 1} : Finset (Fin 3)) (0 : Fin 3) : ℝ) =
      triangleGraph.degree (0 : Fin 3) -
        (triangleGraph.induce ({0, 1} : Finset (Fin 3))).degree ⟨0, by simp⟩ ∧
    (triangleGraph.degreePreservingInduce ({0, 1} : Finset (Fin 3))).degree ⟨0, by simp⟩ =
      triangleGraph.degree (0 : Fin 3) ∧
    (triangleGraph.degreePreservingInduce ({0, 1} : Finset (Fin 3))).conductance ≤
      (triangleGraph.induce ({0, 1} : Finset (Fin 3))).conductance := by
  have h := cutConductanceAndDegreePreservingInducedSubgraphs triangleGraph
  exact ⟨h.1 0, h.2.1 {0, 1} 0 (by simp), h.2.2.1 {0, 1} 0 (by simp), h.2.2.2 {0, 1}⟩

/-- Positive test 2: a single self-loop contributes `1` (not `2`) to `loopGraph.degree ()`. -/
example : loopGraph.degree () = 1 := by
  rw [(cutConductanceAndDegreePreservingInducedSubgraphs loopGraph).1 ()]
  have hc : (EndpointMapMultigraph.incident loopGraph.end₁ loopGraph.end₂ () Finset.univ).card =
      1 := by
    refine Finset.card_eq_one.mpr ⟨(), ?_⟩
    ext e
    simp [EndpointMapMultigraph.mem_incident]
  exact_mod_cast hc

/-- Negative boundary test: the ordinary induced subgraph `G[S]` does NOT preserve vertex degrees
in general, unlike `G.degreePreservingInduce S`. On `K₃` with `S = {0, 1}`, vertex `0` has
`boundaryDegree S 0 = 1 > 0`, so `(K₃.induce S).degree ⟨0, _⟩ ≠ K₃.degree 0`. -/
example :
    (triangleGraph.induce ({0, 1} : Finset (Fin 3))).degree ⟨0, by simp⟩ ≠
      triangleGraph.degree (0 : Fin 3) := by
  let S : Finset (Fin 3) := {0, 1}
  have hsub := (cutConductanceAndDegreePreservingInducedSubgraphs triangleGraph).2.1 S 0
    (by simp [S])
  have hbdry : triangleGraph.boundaryDegree S 0 = 1 := by
    rw [FiniteMultigraph.boundaryDegree]
    refine Finset.card_eq_one.mpr ⟨1, ?_⟩
    ext e
    rw [EndpointMapMultigraph.mem_incident, Finset.mem_singleton]
    unfold EndpointMapMultigraph.cut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases e <;> simp [S]
  intro heq
  have hbdryR : (triangleGraph.boundaryDegree S 0 : ℝ) = 1 := by exact_mod_cast hbdry
  linarith

end MathlibExt.GraphTheory.CutConductanceCompleteTest
