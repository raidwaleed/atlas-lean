/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Sharp pointwise bound for a mean-zero primitive

`MathlibExt.mean_zero_primitive_sharp` computes the norm of the centered indicator that
represents evaluation of the left primitive on the mean-zero subspace of complex `L²`.
-/

open MeasureTheory Set Real
open scoped ComplexInnerProductSpace

namespace MathlibExt

/-- **Sharp pointwise bound for a mean-zero primitive.** Write `P h x` for the integral of `h`
over `(0, x)`, and `N h` for its squared `L²` norm on `(0, π)` with respect to Lebesgue measure.
If `h` is complex-valued, square-integrable there, and has integral zero, its left primitive
vanishes at `0` and `π`, and `‖P h x‖ ^ 2 ≤ c x * N h` for `0 ≤ x ≤ π`, where
`c x = x * (π - x) / π`. At every interior `x`, the indicator of `(0, x)` minus `x / π` is
square-integrable with mean zero. Its squared norm and its primitive at `x` both equal `c x`,
which is positive, so this function attains equality. -/
public theorem mean_zero_primitive_sharp :
    let μ := volume.restrict (Ioo (0 : ℝ) π)
    let P := fun (h : ℝ → ℂ) (x : ℝ) ↦ ∫ t in Ioo 0 x, h t
    let N := fun h : ℝ → ℂ ↦ ∫ t, ‖h t‖ ^ 2 ∂μ
    let c := fun x : ℝ ↦ x * (π - x) / π
    let u := fun (x t : ℝ) ↦ (Ioo 0 x).indicator (fun _ ↦ (1 : ℂ)) t - ↑(x / π)
    (∀ h : ℝ → ℂ, MemLp h 2 μ → (∫ t, h t ∂μ) = 0 → P h 0 = 0 ∧ P h π = 0 ∧
      ∀ x ∈ Icc 0 π, ‖P h x‖ ^ 2 ≤ c x * N h) ∧
    ∀ x ∈ Ioo 0 π, MemLp (u x) 2 μ ∧ (∫ t, u x t ∂μ) = 0 ∧ P (u x) x = ↑(c x) ∧
      N (u x) = c x ∧ 0 < N (u x) ∧ ‖P (u x) x‖ ^ 2 = c x * N (u x) := by
  intro μ P N c u
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hu (x : ℝ) : MemLp (u x) 2 μ :=
    ((memLp_const (1 : ℂ)).indicator measurableSet_Ioo.nullMeasurableSet).sub (memLp_const _)
  have hP (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      P (u x) y = ↑x - (y : ℂ) * ↑(x / π) := by
    have hsub : Ioo 0 x ⊆ Ioo 0 y := Ioo_subset_Ioo le_rfl hxy
    simp only [P, u]
    rw [integral_sub ((integrable_const _).indicator measurableSet_Ioo) (integrable_const _),
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      setIntegral_const, setIntegral_const, Real.volume_real_Ioo_of_le hx,
      Real.volume_real_Ioo_of_le (hx.trans hxy)]
    simp [Complex.real_smul]
  have hmean (x : ℝ) (hx : x ∈ Icc 0 π) : (∫ t, u x t ∂μ) = 0 := by
    change P (u x) π = 0
    rw [hP x π hx.1 hx.2, Complex.ofReal_div, mul_div_cancel₀ _ (by exact_mod_cast pi_ne_zero),
      sub_self]
  have hval (x : ℝ) (hx : 0 ≤ x) : P (u x) x = ↑(c x) := by
    rw [hP x x hx le_rfl]
    simp only [c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp
  -- The constant subtracted from the indicator pairs to zero with every mean-zero input.
  have hpair (x : ℝ) (hx : x ≤ π) {h : ℝ → ℂ} (hh : MemLp h 2 μ) (h0 : (∫ t, h t ∂μ) = 0) :
      ⟪(hu x).toLp (u x), hh.toLp h⟫ = P h x := by
    have hi := hh.integrable (by simp)
    rw [L2.inner_def]
    calc
      _ = ∫ t, (Ioo 0 x).indicator h t - h t * ↑(x / π) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hu x).coeFn_toLp, hh.coeFn_toLp] with t ht ht'
        rw [ht, ht']
        by_cases htx : t ∈ Ioo 0 x <;> simp [u, htx, mul_sub]
      _ = P h x := by
        rw [integral_sub (hi.indicator measurableSet_Ioo) (hi.mul_const _),
          integral_mul_const, h0, zero_mul, sub_zero, integral_indicator measurableSet_Ioo]
        exact congrArg (fun ν ↦ ∫ t, h t ∂ν)
          (Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl hx))
  have hnorm {h : ℝ → ℂ} (hh : MemLp h 2 μ) : ‖hh.toLp h‖ ^ 2 = N h := by
    rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with t ht
    rw [ht, inner_self_eq_norm_sq]
  have hN (x : ℝ) (hx : x ∈ Icc 0 π) : N (u x) = c x := by
    rw [← hnorm (hu x), ← @inner_self_eq_norm_sq ℂ, hpair x hx.2 (hu x) (hmean x hx),
      hval x hx.1]
    rfl
  constructor
  · intro h hh h0
    refine ⟨by simp [P], h0, fun x hx ↦ ?_⟩
    rw [← hpair x hx.2 hh h0, ← hN x hx, ← hnorm (hu x), ← hnorm hh, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  · intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hc : 0 < c x := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) pi_pos
    refine ⟨hu x, hmean x hx', hval x hx.1.le, hN x hx', (hN x hx').symm ▸ hc, ?_⟩
    rw [hval x hx.1.le, hN x hx', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, sq]

end MathlibExt
