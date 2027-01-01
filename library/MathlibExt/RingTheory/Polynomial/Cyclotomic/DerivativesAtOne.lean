/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import MathlibExt.Analysis.SpecialFunctions.CompleteExponentialAutonomousFunction
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
public import MathlibExt.NumberTheory.ArithmeticFunction.JordanTotient
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.BernoulliSecondKindBernoulliSecondEqNegSum

/-!
# Derivatives of cyclotomic polynomials at one

For `n ≥ 2` the derivatives at `1` of the cyclotomic polynomial of index `n` have a formula in terms
of Bernoulli numbers, Stirling numbers of the first kind and Jordan's totients of `n`. It is stated
first for the logarithmic derivatives, the derivatives of `f' / f`. The ordinary derivatives follow
by the complete Bell polynomials.

By Möbius inversion it is enough to know the logarithmic derivatives of the geometric sums
`1 + X + ⋯ + X ^ (d - 1)`. Their values at `1` are sums over the roots of unity of order dividing
`d`, other than `1`. By Lehmer's evaluation, the value of order `k` is `k!` times the coefficient of
`X ^ k` in a formal logarithm, which is computed first in the variable `exp X`.

## Main definitions

* `RatFunc.derivative`: the derivative of a rational function.
* `RatFunc.higherLogDeriv`: the logarithmic derivatives of all orders.

## Main results

* `RatFunc.higherLogDeriv_cyclotomic`: the reduction to geometric sums.
* `RatFunc.eval_one_higherLogDeriv_geom_sum`: the values for a geometric sum.
* `PowerSeries.logOf_geom_sum_exp`: the logarithm of a geometric sum in `exp X`.
* `IsPrimitiveRoot.neg_factorial_mul_sum_inv_sub_one_pow`: Lehmer's evaluation.
* `RatFunc.eval_one_higherLogDeriv_cyclotomic`: the logarithmic derivatives at `1`.
* `Polynomial.iterate_derivative_cyclotomic_eval_one_div`: the ordinary derivatives at `1`.

## References

* [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
  polynomials: old and new* (§§2.1–2.8, pp. 4–10, and §3, pp.
  10–13)][herrerapoyatos2021coefficients]
-/

public section

open Finset Polynomial
open scoped Nat

namespace RatFunc

variable {K : Type*} [Field K]

section Derivative

/-- The quotient rule does not depend on the fraction. -/
private theorem quotient_rule {p q r s : K[X]} (hq : q ≠ 0) (hs : s ≠ 0) (h : p * s = r * q) :
    algebraMap K[X] (RatFunc K) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        algebraMap K[X] (RatFunc K) (q ^ 2) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative r * s - r * Polynomial.derivative s) /
        algebraMap K[X] (RatFunc K) (s ^ 2) := by
  rw [div_eq_div_iff (algebraMap_ne_zero (pow_ne_zero 2 hq))
    (algebraMap_ne_zero (pow_ne_zero 2 hs)), ← map_mul, ← map_mul]
  congr 1
  have h' := congrArg Polynomial.derivative h
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h'
  linear_combination q * s * h' -
    (Polynomial.derivative q * s + q * Polynomial.derivative s) * h

/-- The derivative of a rational function by the quotient rule. -/
private noncomputable def derivFun (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K)
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
    algebraMap K[X] (RatFunc K) (f.denom ^ 2)

private theorem derivFun_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    derivFun (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        algebraMap K[X] (RatFunc K) (q ^ 2) :=
  quotient_rule (denom_ne_zero _) hq ((num_mul_eq_mul_denom_iff hq).2 rfl)

private theorem exists_eq_div (f : RatFunc K) : ∃ p q : K[X], q ≠ 0 ∧
    f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
  ⟨f.num, f.denom, denom_ne_zero f, (num_div_denom f).symm⟩

/-- **The derivative of a rational function.** Let `K` be a field. This is the derivation of the
field of rational functions over `K` that is linear over `K` and sends `X` to `1`. It sends the
quotient `p / q` of two polynomials with `q ≠ 0` to `(p' * q - p * q') / q ^ 2`. The definition
applies this rule to the reduced fraction.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.8, p. 10, where ordinary derivatives of rational functions over the
complex numbers are used)][herrerapoyatos2021coefficients]. The form for any field is defined here.
-/
@[expose]
noncomputable def derivative : Derivation K (RatFunc K) (RatFunc K) :=
  .mk' { toFun := fun f => algebraMap K[X] (RatFunc K)
             (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
           algebraMap K[X] (RatFunc K) (f.denom ^ 2)
         map_add' := fun f g => by
           change derivFun _ = derivFun _ + derivFun _
           obtain ⟨p, q, hq, rfl⟩ := exists_eq_div f
           obtain ⟨r, s, hs, rfl⟩ := exists_eq_div g
           have hq' := algebraMap_ne_zero (K := K) hq
           have hs' := algebraMap_ne_zero (K := K) hs
           rw [div_add_div _ _ hq' hs', ← map_mul, ← map_mul, ← map_mul, ← map_add,
             derivFun_div _ (mul_ne_zero hq hs), derivFun_div _ hq, derivFun_div _ hs]
           simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul, map_pow]
           field_simp
           ring
         map_smul' := fun c f => by
           change derivFun _ = c • derivFun _
           obtain ⟨p, q, hq, rfl⟩ := exists_eq_div f
           have hq' := algebraMap_ne_zero (K := K) hq
           have h (g : RatFunc K) : c • g = algebraMap K[X] (RatFunc K) (Polynomial.C c) * g := by
             rw [algebraMap_C, smul_eq_C_mul]
           rw [h, h, ← mul_div_assoc, ← map_mul, derivFun_div _ hq,
             derivFun_div _ hq]
           simp only [Polynomial.derivative_mul, Polynomial.derivative_C, map_sub, map_mul,
             zero_mul, zero_add]
           ring }
    fun f g => by
      obtain ⟨p, q, hq, rfl⟩ := exists_eq_div f
      obtain ⟨r, s, hs, rfl⟩ := exists_eq_div g
      have hq' := algebraMap_ne_zero (K := K) hq
      have hs' := algebraMap_ne_zero (K := K) hs
      change derivFun _ = _ • derivFun _ + _ • derivFun _
      rw [div_mul_div_comm, ← map_mul, ← map_mul, derivFun_div _ (mul_ne_zero hq hs),
        derivFun_div _ hq, derivFun_div _ hs]
      simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul, map_pow, smul_eq_mul]
      field_simp
      ring

private theorem derivative_algebraMap (p : K[X]) :
    derivative (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p) := by
  have h := derivFun_div p (one_ne_zero (α := K[X]))
  rw [map_one, div_one, Polynomial.derivative_one, mul_one, mul_zero, sub_zero, one_pow, map_one,
    div_one] at h
  exact h

/-- **Higher logarithmic derivatives of a nonzero rational function.** Let `K` be a field, let `f`
be a rational function over `K`, and let `k ≥ 1`. The logarithmic derivative of order `k` of `f` is
the derivative of order `k - 1` of `f' / f`, where the derivative is `RatFunc.derivative` and the
one of order `0` is the function itself. Its value at a point `z` of `K` that is neither a zero nor
a pole of `f` is given by `RatFunc.eval`. If `f = 0`, then `f' / f` is `0` by convention. For
`k = 0` the definition gives the logarithmic derivative of order `1`. In the source `K` is the field
of complex numbers and `f` is not zero.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.8, p. 10)][herrerapoyatos2021coefficients]. The general form is
defined here. -/
@[expose]
noncomputable def higherLogDeriv (k : ℕ) (f : RatFunc K) : RatFunc K :=
  (derivative (K := K))^[k - 1] (derivative f / f)

private theorem higherLogDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (h : ∀ i ∈ s, f i ≠ 0) (k : ℕ) :
    higherLogDeriv k (∏ i ∈ s, f i) = ∑ i ∈ s, higherLogDeriv k (f i) := by
  classical
  have h1 : derivative (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, derivative (f i) / f i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h2 := h a (mem_insert_self a s)
      have h3 : ∏ i ∈ s, f i ≠ 0 := prod_ne_zero_iff.2 fun i hi => h i (mem_insert_of_mem hi)
      rw [prod_insert ha, sum_insert ha, ← ih fun i hi => h i (mem_insert_of_mem hi),
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  rw [higherLogDeriv, h1]
  unfold higherLogDeriv
  generalize k - 1 = m
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum]

end Derivative

section Evaluation

/-- The numerators of the derivatives of `f' / f`. -/
private noncomputable def iterNum (f : K[X]) : ℕ → K[X]
  | 0 => Polynomial.derivative f
  | m + 1 => Polynomial.derivative (iterNum f m) * f -
      ((m + 1 : ℕ) : K[X]) * iterNum f m * Polynomial.derivative f

private theorem iterate_derivation {A : Type*} [CommRing A] [Algebra K A] (D : Derivation K A A)
    (ψ : K[X] →+* A) (h : ∀ p, D (ψ p) = ψ (Polynomial.derivative p)) (f : K[X]) {u : A}
    (hu : u * ψ f = 1) (m : ℕ) :
    D^[m] (ψ (Polynomial.derivative f) * u) = ψ (iterNum f m) * u ^ (m + 1) := by
  have hD : D u = -(u ^ 2 * ψ (Polynomial.derivative f)) := by
    have h1 := congrArg D hu
    rw [D.leibniz, D.map_one_eq_zero, h, smul_eq_mul, smul_eq_mul] at h1
    linear_combination u * h1 - D u * hu
  induction m with
  | zero => simp [iterNum]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, D.leibniz_pow, h, hD, iterNum, map_sub,
      map_mul, map_mul, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    linear_combination -(ψ (Polynomial.derivative (iterNum f m))) * u ^ (m + 1) * hu

private theorem eval_div {p q : K[X]} {z : K} (hq : q.eval z ≠ 0) :
    eval (RingHom.id K) z (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval z / q.eval z := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have h := congrArg (Polynomial.eval z) ((num_mul_eq_mul_denom_iff hq0).2
    (rfl : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q = _))
  have hd : (denom (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)).eval z ≠ 0 :=
    fun h0 => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd p q) h0)
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at h
  rw [eval, eval₂_id, eval₂_id, div_eq_div_iff hd hq, h]

/-- The expansion of a polynomial at `z`, as a power series. -/
private noncomputable def expand (z : K) : K[X] →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom z : K[X] →+* K[X])

private theorem constantCoeff_expand (z : K) (p : K[X]) :
    PowerSeries.constantCoeff (expand z p) = p.eval z := by
  change PowerSeries.constantCoeff ((taylor z p : K[X]) : PowerSeries K) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, taylor_coeff_zero]

private theorem derivative_expand (z : K) (p : K[X]) :
    PowerSeries.derivative (expand z p) = expand z (Polynomial.derivative p) := by
  change PowerSeries.derivative ((taylor z p : K[X]) : PowerSeries K) =
    ((taylor z (Polynomial.derivative p) : K[X]) : PowerSeries K)
  rw [PowerSeries.derivative_coe, taylor_derivative]

private theorem eval_higherLogDeriv {f : K[X]} {z : K} (hf : f.eval z ≠ 0) (k : ℕ) :
    eval (RingHom.id K) z (higherLogDeriv k (algebraMap K[X] (RatFunc K) f)) =
      ((k - 1)! : K) * PowerSeries.coeff (k - 1)
        (expand z (Polynomial.derivative f) * (expand z f)⁻¹) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hc : PowerSeries.constantCoeff (expand z f) ≠ 0 := by rwa [constantCoeff_expand]
  have h1 := iterate_derivation derivative (algebraMap K[X] (RatFunc K)) derivative_algebraMap f
    (inv_mul_cancel₀ (algebraMap_ne_zero hf0)) (k - 1)
  have h2 : ((k - 1)! : K) * PowerSeries.coeff (k - 1)
      (expand z (Polynomial.derivative f) * (expand z f)⁻¹) =
        (iterNum f (k - 1)).eval z * (f.eval z)⁻¹ ^ (k - 1 + 1) := by
    have h3 := congrArg PowerSeries.constantCoeff (iterate_derivation PowerSeries.derivative
      (expand z) (derivative_expand z) f (PowerSeries.inv_mul_cancel _ hc) (k - 1))
    rw [PowerSeries.constantCoeff_iterate_derivative] at h3
    rw [h3, map_mul, map_pow, constantCoeff_expand, PowerSeries.constantCoeff_inv,
      constantCoeff_expand]
  rw [higherLogDeriv, derivative_algebraMap, div_eq_mul_inv, h1, inv_pow, ← map_pow,
    ← div_eq_mul_inv, eval_div (by rw [Polynomial.eval_pow]; exact pow_ne_zero _ hf),
    Polynomial.eval_pow, div_eq_mul_inv, ← inv_pow, ← h2]

private theorem expand_prod {ι : Type*} (s : Finset ι) (f : ι → K[X]) {z : K}
    (h : ∀ i ∈ s, (f i).eval z ≠ 0) :
    expand z (Polynomial.derivative (∏ i ∈ s, f i)) * (expand z (∏ i ∈ s, f i))⁻¹ =
      ∑ i ∈ s, expand z (Polynomial.derivative (f i)) * (expand z (f i))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := h a (mem_insert_self a s)
    have h3 : (∏ i ∈ s, f i).eval z ≠ 0 := by
      rw [eval_prod]; exact prod_ne_zero_iff.2 fun i hi => h i (mem_insert_of_mem hi)
    have h4 := PowerSeries.inv_mul_cancel (expand z (f a)) (by rwa [constantCoeff_expand])
    have h5 := PowerSeries.inv_mul_cancel (expand z (∏ i ∈ s, f i))
      (by rwa [constantCoeff_expand])
    rw [prod_insert ha, sum_insert ha, ← ih fun i hi => h i (mem_insert_of_mem hi),
      Polynomial.derivative_mul, map_add, map_mul, map_mul, map_mul, PowerSeries.mul_inv_rev]
    linear_combination expand z (Polynomial.derivative (f a)) * (expand z (f a))⁻¹ * h5 +
      expand z (Polynomial.derivative (∏ i ∈ s, f i)) * (expand z (∏ i ∈ s, f i))⁻¹ * h4

end Evaluation

section GeometricSum

variable (K) in
/-- The geometric sum `1 + X + ⋯ + X ^ (d - 1)`. -/
private noncomputable def geomSum (d : ℕ) : K[X] := ∑ a ∈ range d, Polynomial.X ^ a

private theorem eval_one_geomSum (d : ℕ) : (geomSum K d).eval 1 = d := by
  simp [geomSum]

private theorem algebraMap_geomSum (d : ℕ) :
    algebraMap K[X] (RatFunc K) (geomSum K d) = ∑ a ∈ range d, (X : RatFunc K) ^ a := by
  simp [geomSum]

private theorem coeff_inv_C_add_X {c : K} (hc : c ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c + PowerSeries.X)⁻¹ = (-1) ^ n * (c ^ (n + 1))⁻¹ := by
  have h : PowerSeries.mk (fun n => (-1) ^ n * (c ^ (n + 1))⁻¹) =
      (PowerSeries.C c + PowerSeries.X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simpa using hc)]
    ext n
    rw [mul_add, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
    cases n with
    | zero => simp [hc]
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right n.succ_ne_zero, pow_succ (-1 : K), pow_succ c (n + 1)]
      field_simp
      ring
  rw [← h, PowerSeries.coeff_mk]

private theorem geomSum_eq_prod {ζ : K} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) :
    geomSum K d = ∏ a ∈ Ico 1 d, (Polynomial.X - Polynomial.C (ζ ^ a)) := by
  classical
  have : NeZero d := ⟨hd⟩
  have h1 : (Polynomial.X ^ d - 1 : K[X]) =
      ∏ a ∈ range d, (Polynomial.X - Polynomial.C (ζ ^ a)) := by
    have h0 : nthRootsFinset d (1 : K) = (range d).image (ζ ^ ·) := by
      ext x
      rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hd), mem_image]
      constructor
      · intro hx
        obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hx
        exact ⟨i, mem_range.2 hi, h⟩
      · rintro ⟨i, -, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero hd) hζ, h0, prod_image]
    intro i hi j hj h
    exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  have h2 := geom_sum_mul (Polynomial.X : K[X]) d
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [h1, prod_range_succ', pow_zero, map_one] at h2
  rw [geomSum, mul_right_cancel₀ (X_sub_C_ne_zero 1) h2, prod_Ico_eq_prod_range]
  exact prod_congr rfl fun a _ => by rw [add_comm]

/-- **Logarithmic derivatives of a geometric sum in terms of its roots.** Let `ζ` be a primitive
root of unity of order `d ≥ 1` in a field, and let `k ≥ 1`. The logarithmic derivative of order `k`
of `1 + X + ⋯ + X ^ (d - 1)` has at `1` the value `-(k - 1)!` times the sum of the
`(ζ ^ a - 1) ^ (-k)` over `1 ≤ a < d`. In the source the field is that of the complex numbers and
`d ≥ 2`.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§3.2, (3.8) and the definition immediately following it, p. 11; compare
(3.3), p. 10)][herrerapoyatos2021coefficients]. The form for other fields and for `d = 1` is derived
here. -/
theorem eval_one_higherLogDeriv_geom_sum {ζ : K} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0)
    {k : ℕ} (hk : k ≠ 0) :
    eval (RingHom.id K) 1 (higherLogDeriv k (∑ a ∈ range d, (X : RatFunc K) ^ a)) =
      -((k - 1)! * ∑ a ∈ Ico 1 d, ((ζ ^ a - 1) ^ k)⁻¹) := by
  have h0 : ∀ a ∈ Ico 1 d, (Polynomial.X - Polynomial.C (ζ ^ a)).eval 1 ≠ 0 := fun a ha => by
    rw [eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    have h1 := mem_Ico.1 ha
    exact (hζ.pow_ne_one_of_pos_of_lt (by omega) h1.2).symm
  have h1 : (geomSum K d).eval 1 ≠ 0 := by
    rw [geomSum_eq_prod hζ hd, eval_prod]
    exact prod_ne_zero_iff.2 h0
  rw [← algebraMap_geomSum, eval_higherLogDeriv h1, geomSum_eq_prod hζ hd, expand_prod _ _ h0,
    map_sum, ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have h2 := h0 a ha
  rw [eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
  have h3 : expand 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
      PowerSeries.C (1 - ζ ^ a) + PowerSeries.X := by
    change ((taylor 1 (Polynomial.X - Polynomial.C (ζ ^ a)) : K[X]) : PowerSeries K) = _
    simp
    ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [h3, Polynomial.derivative_X_sub_C, map_one, one_mul, coeff_inv_C_add_X h2, Nat.add_sub_cancel,
    ← neg_sub, neg_pow (ζ ^ a - 1), mul_inv, ← mul_assoc, ← inv_pow, inv_neg, inv_one, ← pow_add]
  rw [show m + (m + 1) = 2 * m + 1 by omega, pow_succ (-1 : K) (2 * m), pow_mul, neg_one_sq,
    one_pow, one_mul, neg_one_mul]

end GeometricSum

section Formal

variable [CharZero K]

/-- The derivative of a formal logarithm. -/
private theorem derivative_logOf_mul {g : PowerSeries K} (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.derivative (PowerSeries.logOf g) * g = PowerSeries.derivative g := by
  have hs : PowerSeries.HasSubst (g - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hg, map_one, sub_self])
  have h := congrArg (PowerSeries.subst (g - 1)) (PowerSeries.derivative_log_mul_one_add_X (A := K))
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_add hs, PowerSeries.subst_X hs,
    ← PowerSeries.coe_substAlgHom hs, map_one, PowerSeries.coe_substAlgHom hs,
    add_sub_cancel] at h
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hs, map_sub, PowerSeries.derivative_one,
    sub_zero]
  linear_combination PowerSeries.derivative g * h

private theorem coeff_bernoulli (j : ℕ) :
    PowerSeries.coeff j (bernoulli'PowerSeries K) = (bernoulli' j : K) / j ! := by
  rw [bernoulli'PowerSeries, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  rfl

/-- **The formal logarithm of a normalized geometric sum after exponential substitution.** Let `K`
be a field of characteristic zero, and let `d ≥ 1`. The power series
`(1 + exp X + ⋯ + (exp X) ^ (d - 1)) / d` has constant coefficient `1`. Its formal logarithm is the
sum over `j ≥ 1` of `B j / j * (d ^ j - 1) * X ^ j / j!`. Here `B j` is the value at `1` of the
Bernoulli polynomial of index `j`, so `B 1 = 1 / 2`; it is `bernoulli' j` in Mathlib. The
coefficient written for `j = 0` is `0`. In the source `d ≥ 2` and `K` is the field of rational
numbers.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.4, (2.7), pp. 6–7, and the first two displays in the proof of
Theorem 3.2, p. 12, as an identity of Taylor coefficients)][herrerapoyatos2021coefficients]. The
form for other fields and for `d = 1` is derived here. -/
theorem _root_.PowerSeries.logOf_geom_sum_exp {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.C (d : K)⁻¹ * ∑ a ∈ range d, PowerSeries.exp K ^ a) = 1 ∧
      PowerSeries.logOf (PowerSeries.C (d : K)⁻¹ * ∑ a ∈ range d, PowerSeries.exp K ^ a) =
        PowerSeries.mk fun j => (bernoulli' j : K) / j * (d ^ j - 1) / (j ! : K) := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  set E := PowerSeries.exp K
  set P := ∑ a ∈ range d, E ^ a
  set B := bernoulli'PowerSeries K
  set r := PowerSeries.mk fun j => (bernoulli' j : K) / j * (d ^ j - 1) / (j ! : K)
  have hP : PowerSeries.constantCoeff P = d := by simp [P, E]
  have h0 : PowerSeries.constantCoeff (PowerSeries.C (d : K)⁻¹ * P) = 1 := by
    rw [map_mul, hP, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hd']
  refine ⟨h0, ?_⟩
  have hE : PowerSeries.derivative E = E := PowerSeries.derivative_exp K
  have h1 : (E - 1) * P = E ^ d - 1 := mul_geom_sum E d
  have h2 : B * (E - 1) = PowerSeries.X * E := bernoulli'PowerSeries_mul_exp_sub_one K
  have h3 : PowerSeries.rescale (d : K) B * (E ^ d - 1) =
      PowerSeries.C (d : K) * PowerSeries.X * E ^ d := by
    have h := congrArg (PowerSeries.rescale (d : K)) h2
    rwa [map_mul, map_mul, map_sub, map_one, PowerSeries.rescale_X,
      ← PowerSeries.exp_pow_eq_rescale_exp] at h
  have h4 : PowerSeries.X * PowerSeries.derivative r = PowerSeries.rescale (d : K) B - B := by
    ext j
    rw [map_sub, PowerSeries.coeff_rescale, coeff_bernoulli]
    cases j with
    | zero => simp
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      have : ((j : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
      push_cast
      field_simp
  have h5 : (E - 1) * PowerSeries.derivative P = PowerSeries.C (d : K) * E ^ d - E * P := by
    have h := congrArg PowerSeries.derivative h1
    rw [Derivation.leibniz, map_sub, map_sub, PowerSeries.derivative_one, hE,
      PowerSeries.derivative_pow, hE, mul_assoc, pow_sub_one_mul hd, smul_eq_mul, smul_eq_mul] at h
    rw [map_natCast]
    linear_combination h
  have hP0 : P ≠ 0 := fun h => hd' (by rw [← hP, h, map_zero])
  have hE0 : E - 1 ≠ 0 := fun h => by
    have := congrArg (PowerSeries.coeff 1) h
    simp [E] at this
  have h6 : PowerSeries.derivative r * P = PowerSeries.derivative P := by
    refine mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero hE0) ?_
    linear_combination (E - 1) * P * h4 + PowerSeries.rescale (d : K) B * h1 + h3 - P * h2 -
      PowerSeries.X * h5
  have h7 := derivative_logOf_mul h0
  refine PowerSeries.derivative.ext (mul_right_cancel₀ hP0 ?_) ?_
  · rw [h6]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul] at h7
    refine mul_left_cancel₀ (a := PowerSeries.C (d : K)⁻¹) ?_ ?_
    · simpa using hd'
    · linear_combination h7
  · rw [PowerSeries.constantCoeff_logOf h0]
    simp [r]

/-- The coefficients of the powers of the formal logarithm. -/
private theorem coeff_log_pow (k j : ℕ) : PowerSeries.coeff k (PowerSeries.log K ^ j) =
    (MetaMathlibExt.signedStirlingFirst k j : K) * j ! / k ! := by
  have h := congrArg (algebraMap ℚ K)
    (MathlibExt.NumberTheory.BernoulliSecondKindWanted.coeff_log_pow k j)
  rw [← PowerSeries.coeff_map, map_pow, PowerSeries.map_log] at h
  rw [h, eq_ratCast]
  push_cast
  rfl

/-- The sum with Bernoulli and Stirling numbers. -/
private theorem factorial_mul_coeff_expand_geomSum {d : ℕ} (hd : d ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ((k - 1)! : K) * PowerSeries.coeff (k - 1)
        (expand 1 (Polynomial.derivative (geomSum K d)) * (expand 1 (geomSum K d))⁻¹) =
      ∑ j ∈ Icc 1 k, (bernoulli' j : K) / j * MetaMathlibExt.signedStirlingFirst k j *
        (d ^ j - 1) := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  obtain ⟨h1, h2⟩ := PowerSeries.logOf_geom_sum_exp (K := K) hd
  set u := PowerSeries.C (d : K)⁻¹ * ∑ a ∈ range d, PowerSeries.exp K ^ a
  set g := PowerSeries.C (d : K)⁻¹ * expand 1 (geomSum K d)
  have hg : PowerSeries.constantCoeff g = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_expand, eval_one_geomSum,
      inv_mul_cancel₀ hd']
  have hs : PowerSeries.HasSubst (PowerSeries.log K) := PowerSeries.HasSubst.log
  have hu : PowerSeries.HasSubst (u - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, h1, map_one, sub_self])
  -- the logarithm at `1 + X` comes from the one at `exp X`
  have h3 : (PowerSeries.logOf u).subst (PowerSeries.log K) = PowerSeries.logOf g := by
    have h4 : (u - 1).subst (PowerSeries.log K) = g - 1 := by
      have h5 : expand 1 (geomSum K d) =
          ∑ a ∈ range d, (1 + PowerSeries.X : PowerSeries K) ^ a := by
        rw [geomSum, map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [map_pow]
        congr 1
        change ((taylor 1 (Polynomial.X : K[X]) : K[X]) : PowerSeries K) = _
        simp [add_comm]
      rw [← PowerSeries.coe_substAlgHom hs]
      simp only [u, g, h5, map_sub, map_mul, map_sum, map_pow, map_one]
      rw [PowerSeries.coe_substAlgHom hs, PowerSeries.subst_exp_log]
      congr 2
      exact PowerSeries.subst_C _
    rw [PowerSeries.logOf_eq, PowerSeries.subst_comp_subst_apply hu hs, h4, PowerSeries.logOf_eq]
  -- its derivative
  have h4 : expand 1 (Polynomial.derivative (geomSum K d)) * (expand 1 (geomSum K d))⁻¹ =
      PowerSeries.derivative (PowerSeries.logOf g) := by
    have h5 := derivative_logOf_mul hg
    have h6 := PowerSeries.mul_inv_cancel (expand 1 (geomSum K d))
      (by rwa [constantCoeff_expand, eval_one_geomSum])
    have h7 : PowerSeries.C (d : K) * PowerSeries.C (d : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd', map_one]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      derivative_expand] at h5
    linear_combination -(PowerSeries.C (d : K)) * (expand 1 (geomSum K d))⁻¹ * h5 +
      (PowerSeries.derivative (PowerSeries.logOf g) * (expand 1 (geomSum K d)) *
        (expand 1 (geomSum K d))⁻¹ - expand 1 (Polynomial.derivative (geomSum K d)) *
          (expand 1 (geomSum K d))⁻¹) * h7 + PowerSeries.derivative (PowerSeries.logOf g) * h6
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [h4, Nat.add_sub_cancel, PowerSeries.coeff_derivative, ← h3, h2, PowerSeries.coeff_subst' hs,
    finsum_eq_sum_of_support_subset (s := Icc 1 (m + 1))]
  · rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h5 : (j ! : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h6 : (m ! : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have h7 : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [PowerSeries.coeff_mk, coeff_log_pow, smul_eq_mul, Nat.factorial_succ]
    push_cast
    field_simp
  · intro j hj
    rw [Function.mem_support, PowerSeries.coeff_mk, coeff_log_pow] at hj
    rw [coe_Icc, Set.mem_Icc]
    constructor
    · by_contra h
      obtain rfl : j = 0 := by omega
      simp at hj
    · by_contra h
      rw [MetaMathlibExt.signedStirlingFirst_eq_zero_of_lt (by omega)] at hj
      simp at hj

/-- **Lehmer's evaluation of the sum over nontrivial roots of unity.** Let `ζ` be a primitive root
of unity of order `d ≥ 1` in a field of characteristic zero, and let `k ≥ 1`. Then `-(k - 1)!` times
the sum of the `(ζ ^ a - 1) ^ (-k)` over `1 ≤ a < d` is the sum over `1 ≤ j ≤ k` of
`B j / j * s(k, j) * (d ^ j - 1)`. Here `B j` is the value at `1` of the Bernoulli polynomial of
index `j`, so `B 1 = 1 / 2`, and `s(k, j)` is the signed Stirling number of the first kind. In the
source the field is that of the complex numbers and `d ≥ 2`.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.5, (2.9)–(2.10), p. 7; §3.2, Theorem 3.2 and its proof,
p. 12)][herrerapoyatos2021coefficients]. The authors credit D. H. Lehmer with the result and follow
a proof by I. Gessel. The form for other fields and for `d = 1` is derived here. -/
theorem _root_.IsPrimitiveRoot.neg_factorial_mul_sum_inv_sub_one_pow {ζ : K} {d : ℕ}
    (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    -((k - 1)! * ∑ a ∈ Ico 1 d, ((ζ ^ a - 1) ^ k)⁻¹) =
      ∑ j ∈ Icc 1 k, (bernoulli' j : K) / j * MetaMathlibExt.signedStirlingFirst k j *
        (d ^ j - 1) := by
  have h1 : (geomSum K d).eval 1 ≠ 0 := by
    rw [eval_one_geomSum]; exact Nat.cast_ne_zero.2 hd
  rw [← eval_one_higherLogDeriv_geom_sum hζ hd hk, ← algebraMap_geomSum, eval_higherLogDeriv h1,
    factorial_mul_coeff_expand_geomSum hd hk]

end Formal

section Cyclotomic

private theorem geomSum_eq_prod_cyclotomic {d : ℕ} (hd : 0 < d) :
    geomSum K d = ∏ e ∈ d.divisors.erase 1, cyclotomic e K :=
  (prod_cyclotomic_eq_geom_sum hd K).symm

/-- **Möbius reduction of cyclotomic logarithmic derivatives to geometric sums.** Let `K` be a
field, let `n ≥ 2`, and let `k ≥ 1`. The logarithmic derivative of order `k` of the cyclotomic
polynomial of index `n` over `K` is the sum, over the divisors `d` of `n`, of `μ (n / d)` times the
one of `1 + X + ⋯ + X ^ (d - 1)`. Here `μ` is the Möbius function. At `1` this geometric sum has the
value `d`, which may be `0` in `K`. In characteristic zero the cyclotomic polynomial and the
geometric sums are not `0` at `1`, so every term of the identity can be evaluated there. In the
source `K` is the field of complex numbers. The statement also covers `k = 0`, where the logarithmic
derivatives are those of order `1`.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.2, (2.2)–(2.4) and Lemma 2.2, p. 5; §3, (3.2),
p. 10)][herrerapoyatos2021coefficients]. The form for other fields is derived here. -/
theorem higherLogDeriv_cyclotomic {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    higherLogDeriv k (algebraMap K[X] (RatFunc K) (cyclotomic n K)) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : RatFunc K) *
          higherLogDeriv k (∑ a ∈ range d, (X : RatFunc K) ^ a) ∧
      (∀ d ∈ n.divisors, (∑ a ∈ range d, (Polynomial.X : K[X]) ^ a).eval 1 = d) ∧
      (CharZero K → (cyclotomic n K).eval 1 ≠ 0) := by
  refine ⟨?_, fun d _ => eval_one_geomSum d, fun _ => ?_⟩
  · let F (e : ℕ) : RatFunc K :=
      if e = 1 then 0 else higherLogDeriv k (algebraMap K[X] (RatFunc K) (cyclotomic e K))
    have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := F)
      (g := fun d => higherLogDeriv k (∑ a ∈ range d, (X : RatFunc K) ^ a))).1 (fun d hd => ?_) n
        (by omega)
    · rw [Nat.sum_divisorsAntidiagonal' (fun x y => (ArithmeticFunction.moebius x : RatFunc K) *
        higherLogDeriv k (∑ a ∈ range y, (X : RatFunc K) ^ a))] at h
      rw [h]
      exact (ite_eq_right (by omega)).symm
    · rw [← algebraMap_geomSum, geomSum_eq_prod_cyclotomic hd, map_prod, higherLogDeriv_prod _ _
        fun e _ => algebraMap_ne_zero (cyclotomic_ne_zero e K)]
      rw [← sum_erase _ (show F 1 = 0 from ite_eq_left rfl)]
      exact sum_congr rfl fun e he => ite_eq_right (ne_of_mem_erase he)
  · have h := prod_cyclotomic_eq_geom_sum (show 0 < n by omega) K
    have h1 := congrArg (Polynomial.eval 1) h
    rw [eval_prod] at h1
    have h2 : ∏ e ∈ n.divisors.erase 1, (cyclotomic e K).eval 1 ≠ 0 := by
      rw [h1]
      have := eval_one_geomSum (K := K) n
      rw [geomSum] at this
      rw [this]
      exact Nat.cast_ne_zero.2 (by omega)
    exact prod_ne_zero_iff.1 h2 n (mem_erase.2 ⟨by omega, Nat.mem_divisors_self n (by omega)⟩)

/-- **Jordan totient formula for cyclotomic logarithmic derivatives at one.** Let `K` be a field of
characteristic zero, let `n ≥ 2`, and let `k ≥ 1`. The logarithmic derivative of order `k` of the
cyclotomic polynomial of index `n` over `K` has at `1` the value `∑ B j * s(k, j) / j * J j n`,
where `j` runs over `1 ≤ j ≤ k`. Here `B j` is the value at `1` of the Bernoulli polynomial of index
`j`, so `B 1 = 1 / 2`, `s(k, j)` is the signed Stirling number of the first kind, and `J j` is
Jordan's totient of order `j`. In the source `K` is the field of complex numbers.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (§2.1, p. 4; §2.2, (2.2) and Lemma 2.2, p. 5; §2.8, p. 10; Theorem 3.3 and
its proof, p. 13)][herrerapoyatos2021coefficients]. The form for other fields is derived here. -/
theorem eval_one_higherLogDeriv_cyclotomic [CharZero K] {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k ≠ 0) :
    eval (RingHom.id K) 1 (higherLogDeriv k (algebraMap K[X] (RatFunc K) (cyclotomic n K))) =
      ∑ j ∈ Icc 1 k, (bernoulli' j : K) * MetaMathlibExt.signedStirlingFirst k j / j *
        ArithmeticFunction.jordanTotient j n := by
  have h0 {e : ℕ} (he : 2 ≤ e) : (cyclotomic e K).eval 1 ≠ 0 :=
    (higherLogDeriv_cyclotomic he 0).2.2 inferInstance
  let v (f : K[X]) : K := ((k - 1)! : K) * PowerSeries.coeff (k - 1)
    (expand 1 (Polynomial.derivative f) * (expand 1 f)⁻¹)
  let F (e : ℕ) : K := if e = 1 then 0 else v (cyclotomic e K)
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := F)
    (g := fun d => v (geomSum K d))).1 (fun d hd => ?_) n (by omega)
  · rw [Nat.sum_divisorsAntidiagonal' (fun x y => (ArithmeticFunction.moebius x : K) *
      v (geomSum K y))] at h
    have h1 : ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) = 0 := by
      rw [Nat.sum_div_divisors n ArithmeticFunction.moebius,
        ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
        ArithmeticFunction.one_apply_ne (by omega)]
    rw [eval_higherLogDeriv (h0 hn)]
    change v (cyclotomic n K) = _
    rw [← show F n = v (cyclotomic n K) from ite_eq_right (by omega), ← h]
    have h2 : ∀ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * v (geomSum K d) =
        ∑ j ∈ Icc 1 k, (bernoulli' j : K) * MetaMathlibExt.signedStirlingFirst k j / j *
          (ArithmeticFunction.moebius (n / d) * d ^ j - ArithmeticFunction.moebius (n / d)) := by
      intro d hd
      rw [show v (geomSum K d) = _ from factorial_mul_coeff_expand_geomSum
        (Nat.pos_of_mem_divisors hd).ne' hk, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have h3 := congrArg (Int.cast (R := K)) (ArithmeticFunction.jordanTotient_eq_sum_moebius
      (k := j) (show n ≠ 0 by omega))
    have h4 := congrArg (Int.cast (R := K)) h1
    push_cast at h3 h4
    rw [h3, h4, sub_zero]
  · have h1 : ∀ e ∈ d.divisors.erase 1, (cyclotomic e K).eval 1 ≠ 0 := fun e he => by
      obtain ⟨h2, h3⟩ := mem_erase.1 he
      have := Nat.pos_of_mem_divisors h3
      exact h0 (by omega)
    have h2 : v (∏ e ∈ d.divisors.erase 1, cyclotomic e K) =
        ∑ e ∈ d.divisors.erase 1, v (cyclotomic e K) := by
      simp only [v]
      rw [expand_prod _ _ h1, map_sum, mul_sum]
    change _ = v (geomSum K d)
    rw [geomSum_eq_prod_cyclotomic hd, h2, ← sum_erase _ (show F 1 = 0 from ite_eq_left rfl)]
    exact sum_congr rfl fun e he => ite_eq_right (ne_of_mem_erase he)

/-- The Taylor coefficients of a polynomial are its derivatives. -/
private theorem factorial_mul_coeff_expand (z : K) (p : K[X]) (k : ℕ) :
    (k ! : K) * PowerSeries.coeff k (expand z p) = (Polynomial.derivative^[k] p).eval z := by
  have h (m : ℕ) : (PowerSeries.derivative (R := K))^[m] (expand z p) =
      expand z (Polynomial.derivative^[m] p) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        derivative_expand]
  rw [← PowerSeries.constantCoeff_iterate_derivative, h, constantCoeff_expand]

private theorem completeBellPolynomial_succ (m : ℕ) (x : ℕ → ℂ) :
    MetaMathlibExt.completeBellPolynomial (m + 1) x = ∑ i ∈ range (m + 1),
      (m.choose i : ℂ) * MetaMathlibExt.completeBellPolynomial (m - i) x * x i := by
  rw [MetaMathlibExt.completeBellPolynomial, Nat.strongRecOn_eq]
  rfl

private theorem iterate_derivative_eval_div {f : ℂ[X]} {z : ℂ} (hf : f.eval z ≠ 0) (k : ℕ) :
    (Polynomial.derivative^[k] f).eval z / f.eval z = MetaMathlibExt.completeBellPolynomial k
      fun i => eval (RingHom.id ℂ) z (higherLogDeriv (i + 1) (algebraMap ℂ[X] (RatFunc ℂ) f)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [MetaMathlibExt.completeBellPolynomial_zero]; exact div_self hf
    | succ m =>
      have h1 : expand z (Polynomial.derivative f) =
          expand z (Polynomial.derivative f) * (expand z f)⁻¹ * expand z f := by
        rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_expand]), mul_one]
      have h2 := factorial_mul_coeff_expand z (Polynomial.derivative f) m
      rw [h1, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum] at h2
      rw [completeBellPolynomial_succ, Function.iterate_succ_apply, ← h2, sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hi := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [← ih (m - i) (by omega), eval_higherLogDeriv hf, Nat.add_sub_cancel,
        ← factorial_mul_coeff_expand, Nat.cast_choose ℂ hi]
      have h3 : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
      have h4 : ((m - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (m - i).factorial_ne_zero
      field_simp

/-- **Ordinary derivatives of a cyclotomic polynomial at one.** Let `n ≥ 2`, let `Φ` be the
cyclotomic polynomial of index `n` over the complex numbers, and let `k` be a natural number. The
value at `1` of the derivative of order `k` of `Φ`, divided by the value of `Φ` at `1`, is the
complete Bell polynomial of index `k` at `L 1, …, L k`. Here `L m` is `∑ B j * s(m, j) / j * J j n`,
where `j` runs over `1 ≤ j ≤ m`, `B j` is the value at `1` of the Bernoulli polynomial of index `j`,
so `B 1 = 1 / 2`, `s(m, j)` is the signed Stirling number of the first kind, and `J j` is Jordan's
totient of order `j`. The derivative is not divided by `k!`. In Lean the arguments of the Bell
polynomial are counted from `0`, so the one of index `i` is `L (i + 1)`. For `k = 0` both sides are
`1`.

Source: [A. Herrera-Poyatos and P. Moree, *Coefficients and higher order derivatives of cyclotomic
polynomials: old and new* (Theorem 3.4, p. 13, with the complete Bell polynomials of
§2.6)][herrerapoyatos2021coefficients]. As recalled in Theorem 1.1, p. 2, the expanded formula for
positive orders is due to D. H. Lehmer. -/
theorem _root_.Polynomial.iterate_derivative_cyclotomic_eval_one_div {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (Polynomial.derivative^[k] (cyclotomic n ℂ)).eval 1 / (cyclotomic n ℂ).eval 1 =
      MetaMathlibExt.completeBellPolynomial k fun i => ∑ j ∈ Icc 1 (i + 1),
        (bernoulli' j : ℂ) * MetaMathlibExt.signedStirlingFirst (i + 1) j / j *
          ArithmeticFunction.jordanTotient j n := by
  rw [iterate_derivative_eval_div ((higherLogDeriv_cyclotomic hn 0).2.2 inferInstance)]
  congr 1
  funext i
  exact eval_one_higherLogDeriv_cyclotomic hn i.succ_ne_zero

end Cyclotomic

end RatFunc
