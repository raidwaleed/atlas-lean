/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFFirstPointsQIterateDerivative
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Derangements with separated first points at cycle weight $-(s+1)$

Let $A$ be the excedance generating function of all permutations and $D$ that of the
derangements. The Eulerian differential equation $A' = A(xA - (x-1))$ and the equation
$D' = x(A-1)D$ give $(x-1)D^{-1} = xe^u - e^{xu}$ and $(x-1)(A-1)D^{-1} = e^{xu} - e^u$. At cycle
weight $-(s+1)$ the $s$-th derivative of the separated series is a multiple of
$(A-1)^s D^{-(s+1)}$, so it becomes a product of these two exponential series, and comparing
coefficients gives the finite identity.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Corollary 54.
-/

namespace MetaMathlibExt

section Series

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem exists_log (F : PowerSeries R) (hF : constantCoeff F = 1) :
    ∃ L : PowerSeries R, constantCoeff L = 0 ∧ subst L (exp R) = F := by
  refine ⟨logOf F, constantCoeff_logOf hF, ?_⟩
  have h : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log h, subst_exp_log,
    ← coe_substAlgHom h, map_add, map_one, coe_substAlgHom, subst_X h]
  ring

private theorem all_derivative (x : R) :
    derivative (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        (C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1)) := by
  set A := permExcedanceCycleEGF (fun _ _ => True) x 1 with hA
  let P : PowerSeries R := mk fun n => Nat.casesOn n 0 fun k => ((k + 1 : ℚ)⁻¹) • coeff k A
  have hP0 : constantCoeff P = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    rfl
  have hP : derivative P = A := by
    ext n
    rw [coeff_derivative, coeff_mk]
    have hn : (n + 1 : R) = algebraMap ℚ R (n + 1) := by simp
    have hq : (n + 1 : ℚ) ≠ 0 := by positivity
    rw [hn, mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have hF0 : constantCoeff (C x * P - C (x - 1) * PowerSeries.X) = 0 := by simp [hP0]
  have h := exp_eulerianEGF_primitive x P hP0 hP
  rw [← hA] at h
  have hd := congrArg (derivative (R := R)) h
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hF0), derivative_exp, h] at hd
  rw [← hd]
  simp [Derivation.leibniz, hP, smul_eq_mul]

private theorem derangement_constantCoeff (x : R) :
    constantCoeff (permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1) = 1 := by
  have hp : IsRAssociatedCyclePerm 1 0 (1 : Equiv.Perm (Fin 0)) := by
    simp [IsRAssociatedCyclePerm]
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_permExcedanceCycleEGF, Finset.filter_singleton, hp, excedanceCount]

-- A single marked point imposes no condition.
private theorem firstPoints_one (x : R) :
    permExcedanceCycleEGF
        (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles 1 n σ) x 1 =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1 := by
  have hf (n : ℕ) (σ : Equiv.Perm (Fin n)) : FirstPointsInDistinctCycles 1 n σ :=
    fun i j hi hj _ => Fin.ext (by omega)
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  simp [hf]

private theorem tail_one (x : R) :
    permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range 1,
        C (((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) *
          PowerSeries.X ^ n =
      permExcedanceCycleEGF (fun _ _ => True) x 1 - 1 := by
  simp [excedanceCount]

-- The logarithm of the derangement series has derivative `x (A - 1)`.
private theorem log_derivative (x : R) (L : PowerSeries R) (hL0 : constantCoeff L = 0)
    (hL : subst L (exp R) = permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1) :
    derivative L = C x * (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) := by
  have h := rAssociatedPermEGF_firstPoints_q_iterate_derivative x 1 1 1 le_rfl L hL0 hL
  rw [tail_one, Function.iterate_one, firstPoints_one] at h
  simp only [pow_one, one_mul, map_one] at h
  rw [← hL, derivative_subst (HasSubst.of_constantCoeff_zero' hL0), derivative_exp, hL] at h
  have hu : IsUnit (permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1) :=
    isUnit_iff_constantCoeff.mpr (by rw [derangement_constantCoeff]; exact isUnit_one)
  exact hu.mul_left_cancel (h.trans (mul_comm _ _))

private theorem constantCoeff_subst_exp (F : PowerSeries R) (hF : constantCoeff F = 0) :
    constantCoeff (subst F (exp R)) = 1 :=
  (constantCoeff_subst_of_constantCoeff_zero hF (exp R)).trans (by simp)

private theorem series_identity (x : R) (s : ℕ) :
    C ((x - 1) ^ (s + 1)) * (derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) x
          (-((s : R) + 1))) =
      C ((-((s : R) + 1)) ^ s * x ^ s) *
        ((C x * exp R - rescale x (exp R)) * (rescale x (exp R) - exp R) ^ s) := by
  obtain ⟨L, hL0, hL⟩ := exists_log _ (derangement_constantCoeff x)
  have hLd := log_derivative x L hL0 hL
  rw [rAssociatedPermEGF_firstPoints_q_iterate_derivative x _ 1 s le_rfl L hL0 hL, tail_one]
  have hAd := all_derivative x
  have hA0 : constantCoeff (permExcedanceCycleEGF (fun _ _ => True) x 1) = 1 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using
      coeff_zero_permExcedanceCycleEGF_true x (1 : R)
  set A := permExcedanceCycleEGF (fun _ _ => True) x 1
  have hN0 : constantCoeff (-L) = 0 := by simp [hL0]
  set E := subst (-L) (exp R) with hE
  have hE0 : constantCoeff E = 1 := constantCoeff_subst_exp _ hN0
  have hEd : derivative E = -(C x * (A - 1)) * E := by
    rw [hE, derivative_subst (HasSubst.of_constantCoeff_zero' hN0), derivative_exp, map_neg, hLd,
      mul_comm]
  -- The product `A E` is the exponential series.
  have hAE : A * E = exp R := by
    have h := eq_subst_exp_of_derivative_eq_derivative_mul PowerSeries.X (A * E) (by simp)
      (by simp [hA0, hE0]) (by
        rw [Derivation.leibniz, hAd, hEd, derivative_X, smul_eq_mul, smul_eq_mul, map_sub, map_one]
        ring)
    rwa [X_subst] at h
  -- A linear differential equation identifies the cleared inverse of the derangement series.
  have hrd : derivative (rescale x (exp R)) = C x * rescale x (exp R) := by
    ext n
    have h := congrArg (coeff n) (derivative_exp R)
    rw [coeff_derivative] at h
    rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, pow_succ, ← h]
    ring
  have hr0 : constantCoeff (rescale x (exp R)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_exp, pow_zero, one_mul]
  have hCd (a : R) (f : PowerSeries R) : derivative (C a * f) = C a * derivative f := by
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  have hDs (f g : PowerSeries R) : derivative (f - g) = derivative f - derivative g :=
    map_sub _ _ _
  have hG : C (x - 1) * E = C x * exp R - rescale x (exp R) := by
    apply sub_eq_zero.mp
    apply powerSeries_eq_of_derivative_eq_mul (C x) _ 0
    · rw [hDs, hDs, hCd, hCd, hEd, hrd, derivative_exp, map_sub, map_one]
      linear_combination (-(C x * (C x - 1))) * hAE
    · simp
    · simp [hE0, hr0]
  have hT : (A - 1) * (C (x - 1) * E) = rescale x (exp R) - exp R := by
    rw [sub_mul, one_mul, mul_left_comm, hAE, hG, map_sub, map_one]
    ring
  -- The exponential at weight `-(s + 1)` is a power of `E`.
  have hpow : subst (C (-((s : R) + 1)) * L) (exp R) = E ^ (s + 1) := by
    symm
    apply eq_subst_exp_of_derivative_eq_derivative_mul
    · simp [hL0]
    · simp [hE0]
    · rw [Derivation.leibniz_pow, hEd, Derivation.leibniz, hLd, derivative_C, Nat.add_sub_cancel]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_neg, map_add, map_one,
        map_natCast, Nat.cast_add, Nat.cast_one]
      ring
  rw [hpow, ← hG, ← hT, map_pow]
  simp only [mul_pow]
  ring

omit [Algebra ℚ R] in
private theorem coeff_mul_factorial_pow (W : PowerSeries R) (s m : ℕ) :
    (m.factorial : R) * coeff m (W ^ s) =
      ∑ i ∈ Finset.Nat.antidiagonalTuple s m, (Nat.multinomial Finset.univ i : R) *
        ∏ j, (((i j).factorial : R) * coeff (i j) W) := by
  classical
  have hW : W ^ s = ∏ _j : Fin s, W := by simp
  rw [hW, coeff_prod, Finset.mul_sum]
  refine Finset.sum_bij' (fun l _ => (l : Fin s → ℕ))
    (fun i _ => Finsupp.equivFunOnFinite.symm i) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_finsuppAntidiag.mp hl).1
  · intro i hi
    exact Finset.mem_finsuppAntidiag.mpr
      ⟨Finset.Nat.mem_antidiagonalTuple.mp hi, Finset.subset_univ _⟩
  · intro l _
    exact Finsupp.equivFunOnFinite.symm_apply_apply l
  · intro i _
    rfl
  · intro l hl
    have hsum : ∑ j, l j = m := (Finset.mem_finsuppAntidiag.mp hl).1
    rw [Finset.prod_mul_distrib, ← hsum, ← Nat.multinomial_spec, Nat.cast_mul, Nat.cast_prod]
    ring

private theorem factorial_mul_coeff_exp (n : ℕ) :
    (n.factorial : R) * coeff n (exp R) = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [coeff_exp, ← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hn, map_one]

private theorem factorial_mul_coeff_rescale (x : R) (n : ℕ) :
    (n.factorial : R) * coeff n (rescale x (exp R)) = x ^ n := by
  rw [coeff_rescale, mul_left_comm, factorial_mul_coeff_exp, mul_one]

private theorem sum_identity (x : R) (n s : ℕ) :
    (x - 1) ^ (s + 1) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          x ^ excedanceCount (n + s) σ * (-((s : R) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : R) + 1) ^ s * x ^ s *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (x - x ^ l) *
          ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
            (Nat.multinomial Finset.univ i : R) * ∏ j, (x ^ i j - 1) := by
  have h := congrArg (fun f => (n.factorial : R) * coeff n f) (series_identity x s)
  simp only [coeff_C_mul, coeff_iterate_derivative, coeff_permExcedanceCycleEGF] at h
  have hfac : (n.factorial : R) * ((n + 1).ascFactorial s : R) = ((n + s).factorial : R) := by
    rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial]
  have hinv (y : R) : ((n + s).factorial : R) * ((((n + s).factorial : ℚ)⁻¹) • y) = y := by
    have hn : ((n + s).factorial : ℚ) ≠ 0 := by positivity
    rw [← map_natCast (algebraMap ℚ R), ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hn,
      one_smul]
  have hleft (y : R) : (n.factorial : R) * ((x - 1) ^ (s + 1) *
      (((n + 1).ascFactorial s : R) * ((((n + s).factorial : ℚ)⁻¹) • y))) =
      (x - 1) ^ (s + 1) * y := by
    calc
      _ = (x - 1) ^ (s + 1) * (((n.factorial : R) * ((n + 1).ascFactorial s : R)) *
          ((((n + s).factorial : ℚ)⁻¹) • y)) := by ring
      _ = _ := by rw [hfac, hinv]
  rw [hleft] at h
  rw [h, neg_pow, mul_left_comm]
  congr 1
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hfirst : (l.factorial : R) * coeff l (C x * exp R - rescale x (exp R)) = x - x ^ l := by
    rw [map_sub, coeff_C_mul, mul_sub, mul_left_comm, factorial_mul_coeff_exp,
      factorial_mul_coeff_rescale, mul_one]
  have hsecond : ((n - l).factorial : R) * coeff (n - l) ((rescale x (exp R) - exp R) ^ s) =
      ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
        (Nat.multinomial Finset.univ i : R) * ∏ j, (x ^ i j - 1) := by
    rw [coeff_mul_factorial_pow]
    simp only [map_sub, mul_sub, factorial_mul_coeff_exp, factorial_mul_coeff_rescale]
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hi j
    by_contra hj
    have hj0 : i j = 0 := by omega
    exact hi (by rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0]), mul_zero])
  rw [← hfirst, ← hsecond, ← Nat.choose_mul_factorial_mul_factorial hln, Nat.cast_mul,
    Nat.cast_mul]
  ring

end Series

open Polynomial

/-- **Derangements with the first $s$ points in distinct cycles, cycle weight $-(s+1)$.** Let
$n, s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included. Summing
over the derangements $\sigma$ of $n + s$ objects (permutations without fixed points) in which
the first $s$ points lie in pairwise distinct cycles, the identity
$(x - 1)^{s+1} \sum_{\sigma} x^{e(\sigma)} (-s-1)^{c(\sigma)} = (-1)^s (s+1)^s x^s
\sum_{\ell=0}^{n} \binom{n}{\ell} (x - x^\ell) \sum_{i} \binom{n-\ell}{i_1, \dots, i_s}
\prod_{j=1}^{s} (x^{i_j} - 1)$
holds in $\mathbb{Z}[x]$, where for each $\ell$ the tuple $i = (i_1, \dots, i_s)$ runs over the
$s$-tuples of positive integers with $i_1 + \dots + i_s = n - \ell$, and
$\binom{n-\ell}{i_1, \dots, i_s}$ is the multinomial coefficient. This is the corrected form of
the paper's formula, with the denominator $(x-1)^{s+1}$ cleared.

The printed Corollary 54 omits the binomial coefficient $\binom{n}{\ell}$ and is false as
printed: for $s = 1$, $n = 3$ and $x = 2$ the left side is $-4$ and the printed right side is
$-20$. The binomial comes from the paper's own proof, which extracts the coefficient of
$u^n/n!$ from the product of the exponential generating functions
$(\sum_{n \ge 1} (x^n - 1) u^n/n!)^s$ and $\sum_{n \ge 0} (x - x^n)/(x-1)\,u^n/n!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 54 (`jis-2025-25.5.7-cor-54`). -/
public theorem derangement_firstPoints_excedance_cycle_sum_neg_succ (n s : ℕ) :
    (X - 1 : ℤ[X]) ^ (s + 1) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          X ^ excedanceCount (n + s) σ * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s * X ^ s *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℤ[X]) * (X - X ^ l) *
          ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
            (Nat.multinomial Finset.univ i : ℤ[X]) * ∏ j, (X ^ i j - 1) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have h := sum_identity (X : ℚ[X]) n s
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X, Polynomial.map_natCast,
    Polynomial.map_sum, Polynomial.map_prod] using h

end MetaMathlibExt
