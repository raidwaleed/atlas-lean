/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A logarithmically normalized annular profile

Place a one-dimensional probability bump in the positive half of the line. A factor of
half the radius compensates for the two rays and for the logarithmic measure.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma radial_log_integral {g : ℝ → ℝ} (hi : Integrable g)
    (hz : ∀ t ≤ 0, g t = 0) (hg : ∫ t, g t = 1) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ, (|t| * r / 2 * g (|t| * r)) * |t| / t ^ 2) = 1 := by
  let h := fun x ↦ (g x + g (-x)) / 2
  have hh : (∫ x, h x) = 1 := by
    have hj : Integrable (fun x ↦ g (-x)) := hi.comp_neg
    unfold h
    rw [integral_div, integral_add hi hj, integral_neg_eq_self, hg]
    norm_num
  have he (t : ℝ) : (|t| * r / 2 * g (|t| * r)) * |t| / t ^ 2 = r * h (t * r) := by
    have hc : g (|t| * r) = g (t * r) + g (-(t * r)) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, hz _ (neg_nonpos.mpr (mul_nonneg ht hr.le)), add_zero]
      · rw [abs_of_nonpos ht, neg_mul, hz _ (mul_nonpos_of_nonpos_of_nonneg ht hr.le), zero_add]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h, hz _ le_rfl]
    rw [hc]
    unfold h
    field_simp
    ring_nf
    simp only [sq_abs]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_right, hh, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr hr), mul_inv_cancel₀ hr.ne']

/-- In a real inner product space there is a nonnegative smooth function supported on
`1 ≤ ‖x‖ ≤ 2` whose integral against `|t| / t²` along `t ↦ t • u` is one for every nonzero `u`. -/
public theorem exists_log_profile (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ (∀ x, 0 ≤ q x) ∧
      tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 : ℝ) 2} ∧
      ∀ u : E, u ≠ 0 → (∫ t : ℝ, q (t • u) * |t| / t ^ 2) = 1 := by
  let p : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g := p.normed volume
  have hs : Function.support g ⊆ Icc 1 2 := by
    rw [show Function.support g = _ from p.support_normed_eq (μ := volume)]
    intro x hx
    rw [mem_ball, Real.dist_eq] at hx
    change |x - 3 / 2| < 1 / 4 at hx
    constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  let q := fun x : E ↦ ‖x‖ / 2 * g ‖x‖
  have ht : tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 : ℝ) 2} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_norm)
    intro x hx
    exact hs (right_ne_zero_of_mul (show ‖x‖ / 2 * g ‖x‖ ≠ 0 from hx))
  refine ⟨q, ?_, fun x ↦ mul_nonneg (by positivity) (p.nonneg_normed _), ht, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hn : (0 : E) ∉ tsupport q := fun h ↦ by
        have : 1 ≤ ‖(0 : E)‖ := (ht h).1
        norm_num at this
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
    have hnx : ContDiffAt ℝ ∞ (fun y : E ↦ ‖y‖) x := contDiffAt_id.norm ℝ hx
    have hg : ContDiff ℝ ∞ g := p.contDiff_normed
    exact (hnx.div_const _).mul (hg.contDiffAt.comp x hnx)
  · intro u hu
    have hz (t : ℝ) (ht : t ≤ 0) : g t = 0 := by
      by_contra h
      linarith [(hs h).1]
    simp only [q, norm_smul, Real.norm_eq_abs]
    exact radial_log_integral p.integrable_normed hz p.integral_normed (norm_pos_iff.mpr hu)

end FractalUncertainty
