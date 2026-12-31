/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.LinearCombination

/-!
# Analytic estimates for quasi-powers

`MathlibExt.norm_holomorphic_quadratic_remainder` bounds the error of a quadratic expansion
using only the third derivative in the open disc. The corollary
`MathlibExt.norm_holomorphic_quadratic_remainder_on_disc` states the bound with explicit signs
on the radius and the derivative bound.
-/

open Set Metric

namespace MathlibExt

/-- The real Lagrange remainder formula for a linear functional applied to the values of `f`
along the segment from `c` to `c + w`. -/
private lemma projected_quadratic_remainder (f : ℂ → ℂ) (c w : ℂ) (L : ℂ →L[ℝ] ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (c + t • w)) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      L (f (c + w) - f c - deriv f c * w - iteratedDeriv 2 f c / 2 * w ^ 2) =
        L (iteratedDeriv 3 f (c + t • w) * w ^ 3) / 6 := by
  let γ (t : ℝ) := c + t • w
  let F (n : ℕ) (t : ℝ) := L (iteratedDeriv n f (γ t) * w ^ n)
  have hγ (t : ℝ) : HasDerivAt γ w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add c
  have step (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (F n) (F (n + 1) t) t := by
    have ha : AnalyticAt ℂ (iteratedDeriv n f) (γ t) := by
      induction n with
      | zero => rw [iteratedDeriv_zero]; exact hf t ht
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have hd := (ha.differentiableAt.hasDerivAt.comp t (hγ t)).mul_const (w ^ n)
    simpa only [F, Function.comp_def, iteratedDeriv_succ, pow_succ', mul_assoc] using
      L.hasFDerivAt.comp_hasDerivAt t hd
  -- Use within-derivatives at both endpoints as well as in the interior.
  have jet (n : ℕ) : EqOn (iteratedDerivWithin n (F 0) (Icc 0 1)) (F n) (Icc 0 1) := by
    induction n with
    | zero => rw [iteratedDerivWithin_zero]; exact fun _ _ => rfl
    | succ n ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
      exact (step n t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hd (n : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin n (F 0) (Icc 0 1)) (Icc 0 1) := by
    have hF : DifferentiableOn ℝ (F n) (Icc 0 1) :=
      fun t ht => (step n t ht).differentiableAt.differentiableWithinAt
    exact hF.congr fun _ ht => jet n ht
  have htaylor := taylor_mean_remainder_lagrange (f := F 0) (n := 2) (x₀ := 0) (x := 1)
    zero_ne_one
  rw [uIcc_of_le zero_le_one, uIoo_of_lt zero_lt_one] at htaylor
  have hc : ContDiffOn ℝ 2 (F 0) (Icc 0 1) :=
    contDiffOn_of_differentiableOn_deriv (n := 2) fun m _ => hd m
  obtain ⟨t, ht, he⟩ := htaylor hc ((hd 2).mono Ioo_subset_Icc_self)
  refine ⟨t, ht, ?_⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0, taylor_within_zero_eval,
    jet (0 + 1) hz, jet (1 + 1) hz, jet (2 + 1) (Ioo_subset_Icc_self ht)] at he
  norm_num [F, γ, Nat.factorial, smul_eq_mul] at he
  have half : iteratedDeriv 2 f c / 2 * w ^ 2 =
      (2 : ℝ)⁻¹ • (iteratedDeriv 2 f c * w ^ 2) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [half, map_sub, map_sub, map_sub, map_smul, smul_eq_mul]
  linear_combination he

/-- **Cubic remainder on an open disc.** Let $f$ be holomorphic on $|z-c|<r$ and suppose
$|f'''(z)|\le M$ throughout this disc. For $|w|<r$, the quadratic Taylor polynomial centered at
$c$ approximates $f(c+w)$ with error at most $M|w|^3/6$. No boundary regularity is required.
The radius is positive since $|w|<r$, and the bound at $c$ gives $M\ge 0$, so neither sign is
assumed separately. The estimate includes $w=0$ and $M=0$. -/
public theorem norm_holomorphic_quadratic_remainder (f : ℂ → ℂ) (c w : ℂ) (r M : ℝ)
    (hw : ‖w‖ < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hM : ∀ z ∈ ball c r, ‖iteratedDeriv 3 f z‖ ≤ M) :
    ‖f (c + w) - f c - deriv f c * w - iteratedDeriv 2 f c / 2 * w ^ 2‖ ≤ M / 6 * ‖w‖ ^ 3 := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c + t • w ∈ ball c r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw
  -- Choose a real projection that preserves the norm of this specific remainder.
  obtain ⟨L, hL, he⟩ := exists_dual_vector' ℝ
    (f (c + w) - f c - deriv f c * w - iteratedDeriv 2 f c / 2 * w ^ 2)
  obtain ⟨t, ht, h⟩ := projected_quadratic_remainder f c w L fun s hs =>
    hf.analyticAt (isOpen_ball.mem_nhds (hseg s hs))
  change L _ = ‖_‖ at he
  rw [← he, h, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (L.le_opNorm _).trans ?_
  rw [hL, one_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hM _ (hseg t (Ioo_subset_Icc_self ht))) (by positivity)

/-- **Cubic remainder for a holomorphic function on a disc.** Let $r>0$ and $M\ge 0$. If $f$ is
holomorphic on $|z-c|<r$ and $|f'''(z)|\le M$ there, then for every $|w|<r$ the quadratic
Taylor polynomial centered at $c$ approximates $f(c+w)$ with error at most $M|w|^3/6$.
This includes $w=0$ and $M=0$ and requires no boundary regularity.

This form of `norm_holomorphic_quadratic_remainder` retains `_hr` and `_hM`. They follow
respectively from the strict increment bound and the derivative bound at the center. -/
public theorem norm_holomorphic_quadratic_remainder_on_disc (f : ℂ → ℂ) (c : ℂ) (r M : ℝ)
    (_hr : 0 < r) (_hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (ball c r))
    (hb : ∀ z ∈ ball c r, ‖iteratedDeriv 3 f z‖ ≤ M) (w : ℂ) (hw : ‖w‖ < r) :
    ‖f (c + w) - f c - deriv f c * w - iteratedDeriv 2 f c / 2 * w ^ 2‖ ≤ M / 6 * ‖w‖ ^ 3 :=
  norm_holomorphic_quadratic_remainder f c w r M hw hf hb

end MathlibExt
