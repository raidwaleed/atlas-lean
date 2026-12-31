/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import MathlibExt.NumberTheory.ShiftedLegendreOrthogonality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Least squared norm of a monic complex polynomial

`MathlibExt.monic_complex_legendre_minimum` gives the sharp bound on the symmetric unit
interval and the unique polynomial attaining it.
-/

open Polynomial Set intervalIntegral

namespace MathlibExt

private lemma monic_legendre_normalization (n : ℕ) :
    let Q := C ((-1 : ℂ) ^ n * 2 ^ n / ((2 * n).choose n : ℂ)) *
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).comp ((X + 1) * C (1 / 2))
    Q.Monic ∧ Q.natDegree = n := by
  intro Q
  have hb : ((2 * n).choose n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ht : ((X + 1) * C (1 / 2) : ℂ[X]).natDegree = 1 := by
    rw [natDegree_mul_C (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    simp
  have hc : ((X + 1) * C (1 / 2) : ℂ[X]).leadingCoeff = 1 / 2 := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    have hx : (X + 1 : ℂ[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_add_C (1 : ℂ)
    rw [hx, one_mul]
  have hd : ((shiftedLegendre n).map (Int.castRingHom ℂ)).natDegree = n := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre]
  constructor
  · unfold Monic Q
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (ht.trans_ne one_ne_zero), hd, hc,
      leadingCoeff_map_of_injective Int.cast_injective, ← coeff_natDegree,
      natDegree_shiftedLegendre, coeff_shiftedLegendre, Nat.choose_self, ← two_mul]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Nat.cast_one, mul_one, div_pow, one_pow]
    field_simp
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  · unfold Q
    rw [natDegree_C_mul (div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (by norm_num))) hb), natDegree_comp, hd, ht, mul_one]

-- Only the real part of the remainder pairs with the real Legendre polynomial.
private lemma real_part_pullback {n : ℕ} (r : ℂ[X]) (hr : r.degree < n) :
    ∃ v : ℝ[X], v.degree < n ∧ ∀ t : ℝ, v.eval t = (r.eval ((2 * t - 1 : ℝ) : ℂ)).re := by
  let q : ℝ[X] := ∑ i ∈ r.support, C (r.coeff i).re * X ^ i
  have hd : q.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    unfold q
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hji : j ≠ i := by
      rintro rfl
      exact (mem_support_iff.mp hi) ((degree_lt_iff_coeff_zero r n).mp hr j hj)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hji, mul_zero]
  have he (x : ℝ) : q.eval x = (r.eval (x : ℂ)).re := by
    unfold q
    rw [eval_finsetSum, eval_eq_sum (p := r), sum_def, Complex.re_sum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
  refine ⟨q.comp (C 2 * X - 1), ?_, fun t ↦ ?_⟩
  · have hlin : (C 2 * X - 1 : ℝ[X]).degree = 1 := by compute_degree!
    rw [degree_comp (hlin.symm ▸ zero_lt_one), hlin, mul_one]
    exact hd
  · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, he]

private lemma integral_sq_norm_eval_eq_zero_iff (r : ℂ[X]) :
    (∫ x in (-1 : ℝ)..1, ‖r.eval (x : ℂ)‖ ^ 2) = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hab : (-1 : ℝ) < 1 := by norm_num
  apply ((Set.Icc_infinite hab).image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change r.eval (x : ℂ) = (0 : ℂ[X]).eval (x : ℂ)
  rw [eval_zero]
  by_contra hne
  exact (not_lt.mpr h.le) (intervalIntegral.integral_pos hab (by fun_prop) (fun _ _ ↦ sq_nonneg _)
    ⟨x, hx, pow_pos (norm_pos_iff.mpr hne) 2⟩)

/-- **Least squared norm of a monic polynomial.** For every monic complex polynomial $p$ of
degree $n\ge 0$,
$$
\int_{-1}^1 |p(x)|^2\,dx \ge \frac{2\cdot4^n}{(2n+1)\binom{2n}{n}^2}.
$$
Equality holds exactly for $p=Q_n$, where $Q_n(X)=(-1)^n 2^n\binom{2n}{n}^{-1}L_n((X+1)/2)$
and $L_n$ is the shifted Legendre polynomial. The excess over the bound is
$\int_{-1}^1 |p(x)-Q_n(x)|^2\,dx$, which includes the squares of both the real and imaginary
parts of the remainder. Only the cross term uses the real part alone. -/
public theorem monic_complex_legendre_minimum (n : ℕ) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = n) :
    let Q := C ((-1 : ℂ) ^ n * 2 ^ n / ((2 * n).choose n : ℂ)) *
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).comp ((X + 1) * C (1 / 2))
    let N := ∫ x in (-1 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2
    let b := (2 : ℝ) * 4 ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2)
    b ≤ N ∧ (N = b ↔ p = Q) := by
  intro Q N b
  let r := p - Q
  let c := (-1 : ℝ) ^ n * 2 ^ n / ((2 * n).choose n : ℝ)
  let L := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have hQ : Q.Monic ∧ Q.natDegree = n := monic_legendre_normalization n
  have hdeg : p.degree = n := by rw [degree_eq_natDegree hp.ne_zero, hd]
  have hr : r.degree < n := by
    have heq : p.degree = Q.degree := by rw [hdeg, degree_eq_natDegree hQ.1.ne_zero, hQ.2]
    have hlc := hp.leadingCoeff.trans hQ.1.leadingCoeff.symm
    exact (degree_sub_lt_left heq hp.ne_zero hlc).trans_eq hdeg
  obtain ⟨v, hv, hvx⟩ := real_part_pullback r hr
  have evalQ (t : ℝ) : Q.eval ((2 * t - 1 : ℝ) : ℂ) = ((c * L.eval t : ℝ) : ℂ) := by
    have hx : ((X + 1) * C (1 / 2) : ℂ[X]).eval ((2 * t - 1 : ℝ) : ℂ) = (t : ℂ) := by
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one]
      push_cast
      ring
    have he : ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval (t : ℂ) =
        ((L.eval t : ℝ) : ℂ) := by
      have hcast : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by ext; simp
      rw [← hcast, ← Polynomial.map_map, eval_map]
      exact eval₂_at_apply Complex.ofRealHom t
    unfold Q c
    rw [eval_mul, eval_C, eval_comp, hx, he]
    push_cast
    rfl
  have point (t : ℝ) : ‖p.eval ((2 * t - 1 : ℝ) : ℂ)‖ ^ 2 =
      c ^ 2 * L.eval t ^ 2 + 2 * c * (L.eval t * v.eval t) +
        ‖r.eval ((2 * t - 1 : ℝ) : ℂ)‖ ^ 2 := by
    have hsum : p.eval ((2 * t - 1 : ℝ) : ℂ) =
        r.eval ((2 * t - 1 : ℝ) : ℂ) + ((c * L.eval t : ℝ) : ℂ) := by
      rw [← evalQ, show r = p - Q from rfl, eval_sub, sub_add_cancel]
    rw [hsum, hvx]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have rescale (g : ℝ → ℝ) :
      (∫ t in (0 : ℝ)..1, g (2 * t - 1)) = 2⁻¹ * (∫ x in (-1 : ℝ)..1, g x) := by
    rw [integral_comp_mul_sub g (by norm_num : (2 : ℝ) ≠ 0) 1, smul_eq_mul]
    norm_num
  let E := ∫ x in (-1 : ℝ)..1, ‖r.eval (x : ℂ)‖ ^ 2
  have identity : N = b + E := by
    have hc : c ^ 2 = 4 ^ n / ((2 * n).choose n : ℝ) ^ 2 := by
      unfold c
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
      norm_num
    have hb : b = 2 * (c ^ 2 * (1 / (2 * (n : ℝ) + 1))) := by
      unfold b
      rw [hc]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have h₁ : Continuous (fun t ↦ c ^ 2 * L.eval t ^ 2) := by fun_prop
    have h₂ : Continuous (fun t ↦ 2 * c * (L.eval t * v.eval t)) := by fun_prop
    have h₃ : Continuous (fun t : ℝ ↦ ‖r.eval ((2 * t - 1 : ℝ) : ℂ)‖ ^ 2) := by fun_prop
    have hi := rescale (fun x ↦ ‖p.eval (x : ℂ)‖ ^ 2)
    simp_rw [point] at hi
    rw [integral_add (f := fun t ↦ c ^ 2 * L.eval t ^ 2 + 2 * c * (L.eval t * v.eval t))
        ((h₁.add h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
      integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      integral_const_mul, integral_const_mul, (MetaMathlibExt.shiftedLegendre_orthogonality n).2.1,
      (MetaMathlibExt.shiftedLegendre_orthogonality n).1 v hv,
      rescale (fun x ↦ ‖r.eval (x : ℂ)‖ ^ 2)] at hi
    rw [hb]
    unfold N E
    linarith only [hi]
  have hE : 0 ≤ E := integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rw [identity, add_eq_left, integral_sq_norm_eval_eq_zero_iff, sub_eq_zero]
  exact ⟨le_add_of_nonneg_right hE, Iff.rfl⟩

end MathlibExt
