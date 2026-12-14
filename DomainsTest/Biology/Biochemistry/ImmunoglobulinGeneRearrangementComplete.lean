/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.Biochemistry.ImmunoglobulinGeneRearrangementComplete

/-!
# Tests for `ImmunoglobulinGeneRearrangementComplete`

Provides a positive nonzero instantiation of `card_combinations` in the human IGH/IGK repertoire
range ($v_H = 40, d_H = 23, j_H = 6, v_\kappa = 32, j_\kappa = 5, v_\lambda = 30, j_\lambda = 4$)
and a genuine negative boundary test showing that dropping the single positivity hypothesis
$0 < d_H$ causes strict monotonicity in $v_H$ to fail.
-/

namespace DomainsTest.Biology.Biochemistry.ImmunoglobulinGeneRearrangementComplete

open WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement

/-- Positive nonzero test for `card_combinations` on a human-range immunoglobulin repertoire:
verifies exact heavy, light, pairing, and incremented counts, strict monotonicity at concrete
positive points, and the inclusive human IGH, IGK, and heavy–kappa repertoire bounds. -/
example :
    Fintype.card (Fin 40 × Fin 23 × Fin 6) = 5520 ∧
    Fintype.card ((Fin 32 × Fin 5) ⊕ (Fin 30 × Fin 4)) = 280 ∧
    Fintype.card ((Fin 40 × Fin 23 × Fin 6) × ((Fin 32 × Fin 5) ⊕ (Fin 30 × Fin 4))) = 1545600 ∧
    Fintype.card (Fin 41 × Fin 23 × Fin 6) = 5658 ∧
    Fintype.card (Fin 40 × Fin 23 × Fin 6) < Fintype.card (Fin 41 × Fin 23 × Fin 6) ∧
    (5244 ≤ Fintype.card (Fin 40 × Fin 23 × Fin 6) ∧
      Fintype.card (Fin 40 × Fin 23 × Fin 6) ≤ 6348) ∧
    (155 ≤ Fintype.card (Fin 32 × Fin 5) ∧ Fintype.card (Fin 32 × Fin 5) ≤ 175) ∧
    (812820 ≤ Fintype.card ((Fin 40 × Fin 23 × Fin 6) × (Fin 32 × Fin 5)) ∧
      Fintype.card ((Fin 40 × Fin 23 × Fin 6) × (Fin 32 × Fin 5)) ≤ 1110900) := by
  have h := card_combinations 40 23 6 32 5 30 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨hH, hL, hP, hHv, _, _, _, _, _, _, _, _, _, _, _, _, _, hInc, hHH, hHK, hHHK⟩
  dsimp only at hH hL hP hInc
  have hHumH : 38 ≤ 40 ∧ 40 ≤ 46 ∧ (23 : ℕ) = 23 ∧ (6 : ℕ) = 6 := by decide
  have hHumK : 31 ≤ 32 ∧ 32 ≤ 35 ∧ (5 : ℕ) = 5 := by decide
  refine ⟨hH.trans (by decide), hL.trans (by decide), (hP.trans (by rw [hH, hL])).trans (by decide),
    (hInc.trans (by rw [hH])).trans (by decide),
    hHv (by simp : (40 : ℕ) ∈ Set.Ioi 0) (by simp : (41 : ℕ) ∈ Set.Ioi 0) (by decide),
    hHH hHumH, hHK hHumK, hHHK hHumH hHumK⟩

/-- Genuine negative boundary test for `card_combinations`: when all other hypotheses hold
($v_H = j_H = v_\kappa = j_\kappa = v_\lambda = j_\lambda = 1 > 0$) but $d_H = 0$ (dropping only
`hdH : 0 < dH`), the heavy-chain count collapses identically to $0$ and fails to be strictly
monotone on `Set.Ioi 0`. -/
example :
    ¬ StrictMonoOn (fun v => Fintype.card (Fin v × Fin 0 × Fin 1)) (Set.Ioi 0) := by
  intro hmono
  have hlt := hmono (by simp : (1 : ℕ) ∈ Set.Ioi 0) (by simp : (2 : ℕ) ∈ Set.Ioi 0) (by decide)
  simp at hlt

end DomainsTest.Biology.Biochemistry.ImmunoglobulinGeneRearrangementComplete
