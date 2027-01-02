/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LatentClassKruskalCriterion
import Mathlib.Tactic.NormNum

/-! # Tests for Kruskal's rank criterion for latent class models -/

open WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted
open MathlibExt.Probability.LatentClass

-- The two rows of the identity matrix of size two have exact Kruskal rank two.
example : IsKruskalRank (fun i : Fin 2 ↦ (Pi.single i 1 : Fin 2 → ℝ)) 2 := by
  refine ⟨le_rfl, fun s _ ↦ ?_, fun h ↦ absurd h (lt_irrefl 2)⟩
  simpa [Function.comp_def] using
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp ((↑) : s → Fin 2) Subtype.val_injective

-- Two classes with equal weights and identity conditional laws: every parameter tuple with the
-- same joint law has equal weights and relabels the conditional laws by one permutation.
example (π' : Fin 2 → ℝ) (M₁' M₂' M₃' : Fin 2 → Fin 2 → ℝ) (hπ'₀ : ∀ i, 0 ≤ π' i)
    (hπ'₁ : ∑ i, π' i = 1) (h₁ : ∀ i u, 0 ≤ M₁' i u) (h₁' : ∀ i, ∑ u, M₁' i u = 1)
    (h₂ : ∀ i u, 0 ≤ M₂' i u) (h₂' : ∀ i, ∑ u, M₂' i u = 1) (h₃ : ∀ i u, 0 ≤ M₃' i u)
    (h₃' : ∀ i, ∑ u, M₃' i u = 1)
    (hP : ∀ x₁ x₂ x₃, ∑ i, π' i * M₁' i x₁ * M₂' i x₂ * M₃' i x₃ =
      ∑ i, (1 / 2 : ℝ) * (Pi.single i 1 : Fin 2 → ℝ) x₁ * (Pi.single i 1 : Fin 2 → ℝ) x₂ *
        (Pi.single i 1 : Fin 2 → ℝ) x₃) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ i, π' i = 1 / 2 ∧
      ∀ u, M₁' i u = (Pi.single (σ i) 1 : Fin 2 → ℝ) u := by
  have hK : IsKruskalRank (fun i : Fin 2 ↦ (Pi.single i 1 : Fin 2 → ℝ)) 2 := by
    refine ⟨le_rfl, fun s _ ↦ ?_, fun h ↦ absurd h (lt_irrefl 2)⟩
    simpa [Function.comp_def] using
      (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp ((↑) : s → Fin 2) Subtype.val_injective
  have hnonneg : ∀ (i u : Fin 2), 0 ≤ (Pi.single i 1 : Fin 2 → ℝ) u := by
    intro i u
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hsum : ∀ i : Fin 2, ∑ u, (Pi.single i 1 : Fin 2 → ℝ) u = 1 := by
    intro i
    simp
  obtain ⟨σ, hσ⟩ := kruskal_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1 / 2) _ _ _ (fun _ ↦ by norm_num) (by norm_num) hnonneg hsum hnonneg hsum hnonneg
    hsum (fun _ ↦ by norm_num) hK hK hK (by norm_num) π' M₁' M₂' M₃' hπ'₀ hπ'₁ h₁ h₁' h₂ h₂' h₃ h₃'
    hP
  exact ⟨σ, fun i ↦ ⟨(hσ i).1, (hσ i).2.1⟩⟩
