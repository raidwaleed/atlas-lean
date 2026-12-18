/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.GenericNowhereAnalytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Tests for `Real.SmoothUnitInterval.exists_dense_Gδ_nowhere_analytic`
-/

namespace MathlibExtTest.Analysis.Calculus.GenericNowhereAnalytic

open Real Real.SmoothUnitInterval Set Filter Topology

/-- Positive test: `exists_dense_Gδ_nowhere_analytic` yields a dense `Gδ` set `G` containing a
smooth function `f : SmoothUnitInterval` within uniform distance `1` of the constant function `1`
that is nowhere analytic on `[0, 1]`. -/
theorem exists_nowhere_analytic_near_one :
    ∃ f : SmoothUnitInterval,
      (∀ x : Icc (0 : ℝ) 1, |f x - 1| < 1) ∧
      ∀ x : Icc (0 : ℝ) 1,
        ¬ AnalyticWithinAt ℝ (IccExtend zero_le_one f.toFun) (Icc 0 1) x := by
  obtain ⟨G, hG_dense, _, hG_na⟩ := exists_dense_Gδ_nowhere_analytic
  let f₁ : SmoothUnitInterval := ofContDiffOn (contDiffOn_const (c := (1 : ℝ)))
  let U : Set SmoothUnitInterval := {f | ∀ x : Icc (0 : ℝ) 1, |f x - 1| < 1}
  have hU_open : IsOpen U := by
    have hball : U = (fun f : SmoothUnitInterval => jet f 0) ⁻¹' Metric.ball (jet f₁ 0) 1 := by
      ext f
      simp only [U, mem_ofPred_eq, mem_preimage, Metric.mem_ball,
        ContinuousMap.dist_lt_iff zero_lt_one, Real.dist_eq, jet_zero_apply, f₁,
        ofContDiffOn_apply]
    rw [hball]
    exact Metric.isOpen_ball.preimage ((continuous_apply 0).comp isClosedEmbedding_jet.continuous)
  have hf₁_mem : f₁ ∈ U := by
    intro x
    simp [f₁]
  obtain ⟨f, hfU, hfG⟩ := hG_dense.inter_open_nonempty U hU_open ⟨f₁, hf₁_mem⟩
  exact ⟨f, hfU, hG_na f hfG⟩

/-- Negative boundary test: the identity function `x ↦ x` on `[0, 1]` is smooth and real analytic
at every point of `[0, 1]`, so any dense `Gδ` witness `G` from `exists_dense_Gδ_nowhere_analytic`
strictly excludes it (`G ≠ Set.univ`). -/
theorem identity_not_in_nowhere_analytic_set :
    ∀ G : Set SmoothUnitInterval,
      (∀ f ∈ G, ∀ x : Icc (0 : ℝ) 1,
        ¬ AnalyticWithinAt ℝ (IccExtend zero_le_one f.toFun) (Icc 0 1) x) →
      ofContDiffOn (contDiffOn_id (s := Icc (0 : ℝ) 1)) ∉ G := by
  intro G hG hmem
  let f_id : SmoothUnitInterval := ofContDiffOn (contDiffOn_id (s := Icc (0 : ℝ) 1))
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hana : AnalyticWithinAt ℝ (IccExtend zero_le_one f_id.toFun) (Icc 0 1) x₀ := by
    have hEq : EqOn (IccExtend zero_le_one f_id.toFun) id (Icc 0 1) := fun y hy => by
      rw [IccExtend_of_mem zero_le_one _ hy]
      rfl
    exact (analyticAt_id (𝕜 := ℝ) (z := (x₀ : ℝ))).analyticWithinAt.congr hEq (hEq x₀.2)
  exact hG f_id hmem x₀ hana

end MathlibExtTest.Analysis.Calculus.GenericNowhereAnalytic
