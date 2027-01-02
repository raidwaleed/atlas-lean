/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsHardness

open MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

example {h : ℕ} (H : SimpleGraph (Fin h)) (hh : 4 < h) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  apply satDec_polyManyOneRed_chromaticNumberHFreeGraphs
  all_goals
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
    omega

-- Also exercise a small graph that fails both embedding tests for adjacency reasons.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (chromaticNumberHFreeGraphsDec (⊤ : SimpleGraph (Fin 3))) := by
  have no {V : Type} {G : SimpleGraph V} (h : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) :
      ¬ (⊤ : SimpleGraph (Fin 3)).IsIndContained G := by
    rintro ⟨f⟩
    exact h (f 0) (f 1) (f 2) (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
      (f.map_adj_iff.mpr (by decide))
  apply satDec_polyManyOneRed_chromaticNumberHFreeGraphs
  · exact no (by decide)
  · apply no
    rintro (x | x) (y | y) (z | z) <;> simp [SimpleGraph.pathGraph_adj]
    omega

#print axioms satDec_polyManyOneRed_chromaticNumberHFreeGraphs
