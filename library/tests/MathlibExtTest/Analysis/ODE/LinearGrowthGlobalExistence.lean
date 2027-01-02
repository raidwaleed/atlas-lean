/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearGrowthGlobalExistence
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for global existence under a linear growth bound

* For a bounded continuous vector field, a solution on the interval `(-1, 1)` is the restriction of
  a solution defined for all times.
* The growth bound cannot be dropped: for the field `x ↦ ‖x‖ • x` in dimension one, the function
  `t ↦ (1 - t)⁻¹ • e`, with `e` the unit vector, is a solution for `t < 1`, and no function that is
  continuous at `1` agrees with it there.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.ODE.LinearGrowthGlobalExistence

open Set WantedExt.Analysis.ODE.LinearGrowthGlobalExistenceWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example (n : ℕ) (f : ℝ × E n → E n) (hf : Continuous f) (B : ℝ) (hB : ∀ p, ‖f p‖ ≤ B)
    (x : ℝ → E n) (hx : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x (f (t, x t)) t) :
    ∃ y : ℝ → E n, (∀ t : ℝ, HasDerivAt y (f (t, y t)) t) ∧ EqOn y x (Ioo (-1) 1) := by
  obtain ⟨y, -, hy, hyx⟩ := global_existence_of_linear_growth n f hf
    (fun T _ => ⟨B, 0, fun t _ x => by simpa using hB (t, x)⟩) 0 (x 0) (Ioo (-1) 1) isOpen_Ioo
    ordConnected_Ioo (by simp) x rfl hx
  exact ⟨y, hy, hyx⟩

example :
    let x : ℝ → E 1 := fun t => (1 - t)⁻¹ • EuclideanSpace.single 0 1
    (∀ t ∈ Iio (1 : ℝ), HasDerivAt x (‖x t‖ • x t) t) ∧
      ¬ ∃ y : ℝ → E 1, ContinuousAt y 1 ∧ EqOn y x (Iio 1) := by
  intro x
  have hnorm {t : ℝ} (ht : t < 1) : ‖x t‖ = (1 - t)⁻¹ := by
    have h : 0 < (1 - t)⁻¹ := inv_pos.2 (sub_pos.2 ht)
    simp only [x, norm_smul, Real.norm_of_nonneg h.le]
    simp
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht0 : 1 - t ≠ 0 := (sub_pos.2 ht).ne'
    have h := (HasDerivAt.fun_inv ((hasDerivAt_id t).const_sub 1) ht0).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    refine h.congr_deriv ?_
    rw [hnorm ht]
    simp only [x, smul_smul, id_eq]
    congr 1
    field_simp
  · rintro ⟨y, hy, hyx⟩
    -- the norm would tend to infinity
    have h₁ : Filter.Tendsto (fun t => ‖y t‖) (nhdsWithin 1 (Iio 1)) (nhds ‖y 1‖) :=
      (hy.norm.tendsto).mono_left nhdsWithin_le_nhds
    have h₂ : Filter.Tendsto (fun t : ℝ => (1 - t)⁻¹) (nhdsWithin 1 (Iio 1)) Filter.atTop := by
      refine Filter.Tendsto.comp tendsto_inv_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h : Continuous fun t : ℝ => 1 - t := by fun_prop
        have h' := h.tendsto 1
        rw [sub_self] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 ht
    refine not_tendsto_nhds_of_tendsto_atTop h₂ _ (h₁.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hyx ht, hnorm ht]

end MathlibExtTest.Analysis.ODE.LinearGrowthGlobalExistence
