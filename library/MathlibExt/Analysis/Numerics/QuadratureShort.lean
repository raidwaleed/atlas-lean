/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Algebra.Polynomial.BigOperators
import MathlibExt.Analysis.Numerical.Certified
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Quadrature error on a short step
-/

open Set Polynomial MeasureTheory

namespace MathlibExt

-- Use one Taylor polynomial, computed within the full step, even at the left endpoint.
private theorem step_remainder {a h M : ℝ} {g : ℝ → ℝ} {n : ℕ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (n + 1) g (Icc a (a + h)))
    (hM : ∀ t ∈ Icc a (a + h), |iteratedDerivWithin (n + 1) g (Icc a (a + h)) t| ≤ M)
    (x : ℝ) (hx : x ∈ Icc a (a + h)) :
    |g x - taylorWithinEval g n (Icc a (a + h)) a x| ≤
      M * h ^ (n + 1) / (n + 1).factorial := by
  have hM₀ := (abs_nonneg _).trans (hM x hx)
  rcases hx.1.eq_or_lt with rfl | hax
  · rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  have hu := uniqueDiffOn_Icc (lt_add_of_pos_right a hh)
  have sub : uIcc a x ⊆ Icc a (a + h) := uIcc_subset_Icc (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  have bound (y : ℝ) (hy : y ∈ uIoo a x) : |iteratedDeriv (n + 1) g y| ≤ M := by
    have hy' := sub (uIoo_subset_uIcc_self hy)
    have hgy := hg.contDiffAt (Filter.mem_of_superset (Icc_mem_nhds_iff.mpr hy) sub)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hu (by simpa using hgy) hy']
    exact hM y hy'
  have same : taylorWithinEval g n (Icc a (a + h)) a x = taylorWithinEval g n (uIcc a x) a x := by
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    have hkg : ContDiffOn ℝ k g (Icc a (a + h)) := hg.of_le (by exact_mod_cast hk'.le)
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset sub (uniqueDiffOn_uIcc hax.ne) hu hkg left_mem_uIcc]
  rw [same]
  refine (Analysis.Numerical.Certified.abs_sub_taylorWithinEval_le (n := n)
    (hg.mono sub) bound).trans ?_
  have hdist : |x - a| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), sub_le_iff_le_add, add_comm]
    exact hx.2
  gcongr

/-- Suppose a finite quadrature rule on `[0,1]` has nodes in this interval and integrates
polynomials of degree at most `p - 1` exactly, where `p ≥ 1`. On any step `[a,a+h]` with
`h > 0`, a function of class `C^p` whose derivative of order `p` has absolute value at most
`M` has quadrature error at most `M h^(p+1) / p!` times `1 + ∑ i, |b i|`. The weights may
have either sign, and the function may vary with the step. -/
public theorem quadrature_short_interval_taylor_bound {ι : Type*} [Fintype ι]
    (p : ℕ) (b c : ι → ℝ) (hp : 1 ≤ p) (hc : ∀ i, c i ∈ Icc 0 1)
    (he : ∀ P : ℝ[X], P.natDegree ≤ p - 1 →
      (∫ t in (0 : ℝ)..1, P.eval t) = ∑ i, b i * P.eval (c i))
    (a h M : ℝ) (g : ℝ → ℝ) (hh : 0 < h) (hg : ContDiffOn ℝ p g (Icc a (a + h)))
    (hM : ∀ t ∈ Icc a (a + h), |iteratedDerivWithin p g (Icc a (a + h)) t| ≤ M) :
    |(∫ t in a..a + h, g t) - h * ∑ i, b i * g (a + c i * h)| ≤
      M * h ^ (p + 1) / p.factorial * (1 + ∑ i, |b i|) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let F := fun t : ℝ => g (a + t * h)
  let B := M * h ^ (n + 1) / (n + 1).factorial
  let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C (h ^ k * iteratedDerivWithin k g (Icc a (a + h)) a / k.factorial) * X ^ k
  have degree : P.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have step : MapsTo (fun t : ℝ => a + t * h) (Icc 0 1) (Icc a (a + h)) := by
    intro t ht
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hh.le),
      add_le_add_right (mul_le_of_le_one_left hh.le ht.2) a⟩
  have rem (t : ℝ) (ht : t ∈ Icc 0 1) : |F t - P.eval t| ≤ B := by
    have hP : P.eval t = taylorWithinEval g n (Icc a (a + h)) a (a + t * h) := by
      unfold P
      rw [taylor_within_apply, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, add_sub_cancel_left, smul_eq_mul, mul_pow]
      ring
    rw [hP]
    exact step_remainder hh (by simpa using hg) hM _ (step ht)
  have hF : ContinuousOn F (Icc 0 1) := hg.continuousOn.comp
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn step
  have hi : |∫ t in (0 : ℝ)..1, F t - P.eval t| ≤ B := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := fun t => F t - P.eval t) (C := B) (by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        exact rem t (Ioc_subset_Icc_self ht))
    simpa using hnorm
  have hs : |∑ i, b i * (F (c i) - P.eval (c i))| ≤ (∑ i, |b i|) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (rem _ (hc i)) (abs_nonneg _)
  have scale : (∫ t in a..a + h, g t) = h * ∫ t in (0 : ℝ)..1, F t := by
    have hs' := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g h a
    rw [smul_eq_mul, mul_zero, mul_one, add_zero] at hs'
    simpa only [F, mul_comm h] using hs'.symm
  rw [scale, ← mul_sub, abs_mul, abs_of_pos hh]
  have cancel : (∫ t in (0 : ℝ)..1, F t) - ∑ i, b i * F (c i) =
      (∫ t in (0 : ℝ)..1, F t - P.eval t) - ∑ i, b i * (F (c i) - P.eval (c i)) := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc zero_le_one)
      (P.continuous.intervalIntegrable _ _), he P degree]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  change h * |(∫ t in (0 : ℝ)..1, F t) - ∑ i, b i * F (c i)| ≤ _
  rw [cancel]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hi hs)) hh.le).trans_eq ?_
  unfold B
  rw [pow_succ h (n + 1)]
  ring

end MathlibExt
