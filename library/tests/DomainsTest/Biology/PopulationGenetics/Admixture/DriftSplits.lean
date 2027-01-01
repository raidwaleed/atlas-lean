/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Admixture.DriftSplits
import DomainsTest.Biology.PopulationGenetics.Admixture.TreeFourPoint

/-! # Tests for private drift and tree splits -/

open MeasureTheory MathlibExt.Biology.PopulationGenetics
open MathlibExt.Biology.PopulationGenetics.FStatistics
open MathlibExtTest.Biology.PopulationGenetics.Admixture.TreeFourPoint

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- A nonzero common weight and a zero-length edge with unrestricted weights.
example (M : DriftModel μ (Fin 2) (Fin 2)) (hw : M.weight 1 0 = 1)
    (h₀ : 0 < M.len 0) (h₁ : M.len 1 = 0) :
    f2 μ M.freq 0 1 = (M.weight 0 0 - 1) ^ 2 * M.len 0 := by
  have h := M.f2_of_private_drift (by decide) (fun _ => 0) (fun _ => 1) (by
    intro e he i hi
    fin_cases e
    · fin_cases i <;> first | exact hw | contradiction
    · exact (he.ne' h₁).elim)
  simpa [Finset.sum_filter, Fin.sum_univ_two, h₀, h₁] using h.2 0 1 (by decide)

-- With three populations both singleton and complementary singleton splits are allowed.
example (pop : Fin 3 → Fin 5) (M : DriftModel μ T.Edge (Fin 3))
    (hw : ∀ i e, M.weight i e = T.weight (pop i) e) :
    ∃ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) ∧ ∀ i j, i ≠ j → f2 μ M.freq i j = s i + s j := by
  apply (M.exists_pendant_lengths_iff T pop hw T_isTree (by decide)).mpr
  intro e _
  have h := Finset.card_le_univ (Finset.univ.filter fun i => M.weight i e = 1)
  rw [Fintype.card_fin] at h
  simp only [Fintype.card_fin]
  omega

-- The existing five-node tree has an internal edge separating 3,4 from 2,0.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : DriftModel μ T.Edge (Fin 5)),
    M.weight = T.weight ∧ M.len e10 = 1 ∧ 1 ≤ f4 μ M.freq 3 2 4 0 := by
  obtain ⟨Ω, _, μ, _, M, hw, hl⟩ :=
    Admixture.exists_driftModel T.weight (fun _ => 1) (fun _ => zero_le_one)
  have hlen : M.len e10 = 1 := by rw [hl]
  refine ⟨Ω, _, μ, M, hw, hlen, ?_⟩
  rw [← hlen]
  have hroot : T.visit 0 1 = 0 := T.visit_root_left (by decide)
  refine (M.len_le_f4_of_split T id (by simp [hw]) T_isTree (by decide) e10
    (by rw [hlen]; norm_num) 3 4 2 0 ?_ ?_ ?_ ?_).1
  all_goals rw [hw, T.weight_eq_visit_of_isTree T_isTree]
  · exact (T.visit_eq_one_iff_reflTransGen_of_isTree T_isTree).mpr
      (Relation.ReflTransGen.single (by simp [T, par, e10]))
  · exact (T.visit_eq_one_iff_reflTransGen_of_isTree T_isTree).mpr
      (Relation.ReflTransGen.single (by simp [T, par, e10]))
  · change T.visit 2 1 ≠ 1
    rw [T.visit_eq_visit_of_parents_eq_singleton (Y := 0) rfl (by decide), hroot]
    exact zero_ne_one
  · exact hroot.trans_ne zero_ne_one
