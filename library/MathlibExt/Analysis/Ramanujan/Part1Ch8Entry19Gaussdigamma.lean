/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Calculus.EulerMaclaurinFormula
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 8, Entry 19

This file proves Ramanujan's asymptotic expansion for the binomial combination of log-power sums
in Entry 19 and identifies their constant terms with derivatives of the Riemann zeta function.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch8

namespace Entry19Gaussdigamma

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum
open MetaMathlibExt (bernoulliKernel_norm_le)

noncomputable section

def chapter8Entry19Approx (n x : ℕ) : ℝ :=
  (n.factorial : ℝ) * x -
    (((bernoulli (n + 1) : ℚ) : ℝ) /
      ((n + 1 : ℕ) * (x : ℝ) ^ n)) -
    ((n : ℝ) * ((bernoulli (n + 2) : ℚ) : ℝ) /
      (2 * (n + 2 : ℕ) * (x : ℝ) ^ (n + 1))) -
    ((n : ℝ) * ((n : ℝ) + 5 / 3) *
      ((bernoulli (n + 3) : ℚ) : ℝ) /
      (8 * (n + 3 : ℕ) * (x : ℝ) ^ (n + 2)))

def chapter8LogPowerSum (m x : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 x, Real.log (k : ℝ) ^ m

def chapter8LogPowerConstant (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    iteratedDeriv m (fun s : ℝ => (riemannZeta (s : ℂ)).re) 0

def chapter8Psi (m x : ℕ) : ℝ :=
  chapter8LogPowerSum m x - chapter8LogPowerConstant m

def chapter8Entry19Combination (n x : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (-1 : ℝ) ^ (n + k) * (n.choose k : ℝ) *
      Real.log (x : ℝ) ^ k * chapter8Psi (n - k) x

def chapter8LogPowerConstantApprox (m x : ℕ) : ℝ :=
  chapter8LogPowerSum m x -
    (∫ t in (1 : ℝ)..(x : ℝ), Real.log t ^ m) -
    (1 / 2 : ℝ) * Real.log (x : ℝ) ^ m +
    (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)

/-- For real `s ≠ 1`, the `m`-th derivative at `s` of the real function `x ↦ (ζ(x)).re` is the real
part of the `m`-th derivative of `ζ` at `s`. -/
private theorem iteratedDeriv_re_riemannZeta (m : ℕ) (s : ℝ) (hs : s ≠ 1) :
    iteratedDeriv m (fun x : ℝ => (riemannZeta (x : ℂ)).re) s =
      (iteratedDeriv m riemannZeta (s : ℂ)).re := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hd := ((analyticOn_riemannZeta s (by simpa using hs)).iterated_deriv m).differentiableAt
    rw [← iteratedDeriv_eq_iterate] at hd
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      EventuallyEq.deriv_eq ((eventually_ne_nhds hs).mono ih)]
    exact hd.hasDerivAt.real_of_complex.deriv

/-! ### Falling factorials and Stirling numbers of the first kind -/

private theorem differentiable_falling_neg (q : ℕ) :
    Differentiable ℂ fun s => chapter7FallingGammaRatio (-s) q :=
  (ch7Entry1Falling_differentiable q).comp differentiable_neg

/-- The `n`-th derivative at `0` of `s ↦ (-s) (-s - 1) ⋯ (-s - q + 1)` is `(-1) ^ q * n!` times the
unsigned Stirling number of the first kind `Nat.stirlingFirst q n`. -/
private theorem iteratedDeriv_falling_neg (q n : ℕ) :
    iteratedDeriv n (fun s => chapter7FallingGammaRatio (-s) q) 0 =
      (-1) ^ q * (n ! * Nat.stirlingFirst q n) := by
  induction q generalizing n with
  | zero => cases n <;> simp [iteratedDeriv_const]
  | succ q ih =>
    have h (j : ℕ) : iteratedDeriv j (fun s : ℂ => -s - q) 0 =
        if j = 0 then -(q : ℂ) else if j = 1 then -1 else 0 := by
      obtain _ | _ | j := j <;> simp [iteratedDeriv_succ', iteratedDeriv_const]
    simp only [chapter7FallingGammaRatio_succ]
    rw [iteratedDeriv_fun_mul (differentiable_falling_neg q).contDiff.contDiffAt (by fun_prop)]
    simp only [h, ih]
    obtain _ | n := n
    · cases q <;> simp
    · rw [sum_range_succ, sum_range_succ, sum_eq_zero fun i hi => ?_]
      · simp [Nat.stirlingFirst_succ_succ, Nat.factorial_succ, pow_succ]
        ring
      · have := mem_range.1 hi
        rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-- Closed form of the unsigned Stirling number of the first kind `Nat.stirlingFirst (n + 2) n`. -/
private theorem stirlingFirst_add_two (n : ℕ) :
    (Nat.stirlingFirst (n + 2) n : ℝ) = n * (n + 1) * (n + 2) * (3 * n + 5) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_self_left]
    push_cast [ih, Nat.cast_choose_two]
    ring

/-! ### The Euler–Maclaurin expansion multiplied by `x ^ s`

Both parts of the theorem come from the derivatives at `s = 0` of
`x ^ s * (∑ k ≤ x, k ^ (-s) - ζ(s))` for natural `x ≥ 1`, which is `scaledSum x s` below. The real
part of the `n`-th derivative is `chapter8Entry19Combination n x` (`combination_eq`). The
Euler–Maclaurin formula and Cauchy's estimate for the derivatives of its remainder expand it in
powers of `x` as `x → ∞` (`combination_sub_expansion_isBigO`). -/

/-- The sum of `k ^ (-s) = exp (-log k * s)` over `1 ≤ k ≤ x`, minus `ζ(s)`. -/
private def sumSubZeta (x : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Icc 1 x, Complex.exp ((-Real.log k : ℝ) * s) - riemannZeta s

/-- `sumSubZeta x s` multiplied by `exp (log x * s)`, which is `x ^ s` for `x ≥ 1`. -/
private def scaledSum (x : ℕ) (s : ℂ) : ℂ := Complex.exp (Real.log x * s) * sumSubZeta x s

/-- The terms down to order `x ^ (1 - M)` of the Euler–Maclaurin expansion of `scaledSum x s`,
written with the Bernoulli numbers for which `B'_1 = 1 / 2`. -/
private def mainPart (M x : ℕ) (s : ℂ) : ℂ :=
  x * (1 - s)⁻¹ + ∑ q ∈ range M,
    ((bernoulli' (q + 1) : ℚ) / ((q + 1)! * x ^ q) : ℂ) * chapter7FallingGammaRatio (-s) q

/-- The real number that is the `n`-th derivative of `mainPart M x` at `0`, see
`iteratedDeriv_mainPart`. -/
private def expansion (M n x : ℕ) : ℝ :=
  n ! * x - ∑ q ∈ range M,
    n ! * Nat.stirlingFirst q n * ((bernoulli (q + 1) : ℚ) : ℝ) / ((q + 1)! * x ^ q)

private theorem iteratedDeriv_mainPart (n M x : ℕ) :
    iteratedDeriv n (mainPart M x) 0 = expansion M n x := by
  have h1 : iteratedDeriv n (fun s : ℂ => (1 - s)⁻¹) 0 = n ! := by
    rw [iteratedDeriv_comp_const_sub]
    simp [iteratedDeriv_eq_iterate, ← mul_assoc, ← mul_pow]
  have h2 (q : ℕ) := ((differentiable_falling_neg q).contDiff (n := n)).contDiffAt (x := 0)
  unfold mainPart expansion
  rw [iteratedDeriv_fun_add (by fun_prop (disch := norm_num)) (by fun_prop),
    iteratedDeriv_fun_sum fun q _ => by fun_prop, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [iteratedDeriv_const_mul_field, h1, iteratedDeriv_falling_neg, bernoulli]
  push_cast
  congr 1
  · ring
  · exact sum_congr rfl fun q _ => by ring

private theorem differentiableOn_sumSubZeta (x : ℕ) : DifferentiableOn ℂ (sumSubZeta x) {1}ᶜ :=
  .sub (by fun_prop) differentiableOn_riemannZeta

private theorem differentiableOn_scaledSum (x : ℕ) : DifferentiableOn ℂ (scaledSum x) {1}ᶜ :=
  .mul (by fun_prop) (differentiableOn_sumSubZeta x)

private theorem differentiableOn_mainPart (M x : ℕ) : DifferentiableOn ℂ (mainPart M x) {1}ᶜ :=
  .add (.const_mul (.inv (by fun_prop) fun _ hs => sub_ne_zero.2 (Ne.symm hs)) _)
    (.fun_sum fun q _ => ((differentiable_falling_neg q).const_mul _).differentiableOn)

private theorem contDiffAt_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {1}ᶜ) (n : ℕ) :
    ContDiffAt ℂ n f 0 :=
  (hf.analyticAt (isOpen_compl_singleton.mem_nhds zero_ne_one)).contDiffAt

private theorem natCpow_eq_exp {k : ℕ} (hk : 0 < k) (s : ℂ) :
    chapter7NatCpow k s = Complex.exp ((Real.log k : ℝ) * s) := by
  rw [chapter7NatCpow, Complex.cpow_eq_pow, Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
    Complex.natCast_log]

/-- The Euler–Maclaurin expansion of `scaledSum x s` with its exact remainder, for `0 < N`, natural
`x > 1`, `s ≠ 1` and `(-s).re < 2 * N`. -/
private theorem scaledSum_eq {N x : ℕ} (hN : 0 < N) (hx : 1 < x) {s : ℂ} (hs : s ≠ 1)
    (hs' : (-s).re < 2 * N) :
    scaledSum x s = mainPart (2 * N + 1) x s - Complex.exp (Real.log x * s) *
      (powerSumRemainderFactor N (-s) * powerSumTail N (-s) x) := by
  rw [scaledSum]
  set u := Complex.exp (Real.log x * s)
  have hu (z : ℂ) : u * chapter7NatCpow x (-s + z) = (x : ℂ) ^ z := by
    rw [natCpow_eq_exp (by omega), ← Complex.exp_add, ← Complex.cpow_eq_pow, ← chapter7NatCpow,
      natCpow_eq_exp (by omega)]
    ring_nf
  have h0 : u * chapter7NatCpow x (-s) = 1 := by simpa using hu 0
  have h1 : u * chapter7NatCpow x (-s + 1) = x := by simpa using hu 1
  have h2 (j : ℕ) : u * chapter7Entry1Term (-s) x j =
      (bernoulli' (2 * j + 1 + 1) : ℚ) / ((2 * j + 1 + 1)! * x ^ (2 * j + 1)) *
        chapter7FallingGammaRatio (-s) (2 * j + 1) := by
    have h := hu (-(2 * j + 1 : ℕ))
    rw [Complex.cpow_neg, Complex.cpow_natCast] at h
    rw [chapter7Entry1Term]; dsimp only; rw [show -s - (2 * (j + 1) : ℕ) + 1 = -s + -(2 * j + 1 : ℕ) by
      push_cast; ring, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    linear_combination (bernoulli (2 * j + 2) / (2 * j + 2)! *
      chapter7FallingGammaRatio (-s) (2 * j + 1)) * h
  -- The term with `q = 0` is `1 / 2`, and the terms with even `q > 0` vanish.
  have h3 (N : ℕ) : 1 / 2 + u * ∑ j ∈ range N, chapter7Entry1Term (-s) x j =
      ∑ q ∈ range (2 * N + 1), ((bernoulli' (q + 1) : ℚ) / ((q + 1)! * x ^ q) : ℂ) *
        chapter7FallingGammaRatio (-s) q := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ← add_assoc, ih, h2, show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by
        ring, sum_range_succ _ (2 * N + 1 + 1), sum_range_succ _ (2 * N + 1),
        bernoulli'_eq_zero_of_odd ⟨N + 1, by ring⟩ (by omega : 1 < 2 * N + 1 + 1 + 1)]
      simp
  have h4 : sumSubZeta x s = chapter7PowerSum (-s) x - riemannZeta s :=
    congrArg (· - riemannZeta s) <| sum_congr rfl fun k hk => by
      rw [natCpow_eq_exp (mem_Icc.1 hk).1]
      simp
  rw [h4, chapter7PowerSum_exact_expansion (-s) N x (neg_inj.not.2 hs) hN hs' hx, neg_neg, mainPart]
  linear_combination 1 / (1 - s) * h1 + 1 / 2 * h0 + h3 N

/-- For `0 < N`, the difference between `scaledSum x s` and `mainPart (2 * N + 1) x s` has norm at
most a constant times `1 / x ^ (2 * N)`, uniformly in `s` with `‖s‖ = 1 / 2` and natural `x > 1`. -/
private theorem norm_scaledSum_sub_mainPart_le {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, ∀ s : ℂ, ‖s‖ = 1 / 2 → ∀ x : ℕ, 1 < x →
      ‖scaledSum x s - mainPart (2 * N + 1) x s‖ ≤ C * (1 / (x : ℝ) ^ (2 * N)) := by
  obtain ⟨K, hK⟩ := bernoulliKernel_norm_le N hN
  have hc : Continuous (powerSumRemainderFactor N) :=
    (ch7Entry1Falling_differentiable _).continuous.div_const _
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A * K, fun s hs x hx => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < x := by positivity
  have hre := abs_le.1 ((Complex.abs_re_le_norm s).trans_eq hs)
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have hT : ‖powerSumTail N (-s) x‖ ≤ K * (x : ℝ) ^ (-s.re - 2 * N) := by
    have ha : -s.re - (2 * N + 1) < -1 := by linarith
    rw [powerSumTail_eq_integral]
    refine (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt ha hx0).const_mul K)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)).trans ?_
    · have ht0 : 0 < t := hx0.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, mul_comm]
      simpa using mul_le_mul_of_nonneg_right (hK t) (Real.rpow_nonneg ht0.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hx0,
        show -s.re - (2 * N + 1) + 1 = -s.re - 2 * N by ring]
      refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hK 0))
      rw [div_le_iff_of_neg (by linarith)]
      nlinarith [Real.rpow_nonneg hx0.le (-s.re - 2 * N)]
  have hR := hA (-s) (by simpa using hs)
  have hA0 := (norm_nonneg _).trans hR
  rw [scaledSum_eq hN hx hs1 (by rw [Complex.neg_re]; linarith), sub_sub_cancel_left, norm_neg,
    norm_mul, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.rpow_def_of_pos hx0]
  calc _ ≤ (x : ℝ) ^ s.re * (A * (K * (x : ℝ) ^ (-s.re - 2 * N))) := by gcongr
    _ = A * K * (x : ℝ) ^ (s.re + (-s.re - 2 * N)) := by rw [Real.rpow_add hx0]; ring
    _ = _ := by
      rw [show s.re + (-s.re - 2 * N) = -((2 * N : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]

/-! ### Derivatives at `0` -/

/-- The real part of the `n`-th derivative at `0` of `exp (c s) * f s`, by the Leibniz rule, for
real `c` and `f` that is `n` times continuously differentiable at `0`. -/
private theorem re_iteratedDeriv_exp_mul {f : ℂ → ℂ} {n : ℕ} (hf : ContDiffAt ℂ n f 0) (c : ℝ) :
    (iteratedDeriv n (fun s => Complex.exp (c * s) * f s) 0).re =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * c ^ k * (iteratedDeriv (n - k) f 0).re := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

private theorem re_iteratedDeriv_sumSubZeta (m x : ℕ) :
    (iteratedDeriv m (sumSubZeta x) 0).re = (-1) ^ m * chapter8Psi m x := by
  unfold sumSubZeta chapter8Psi chapter8LogPowerSum chapter8LogPowerConstant
  rw [iteratedDeriv_fun_sub (by fun_prop) (contDiffAt_zero differentiableOn_riemannZeta m),
    iteratedDeriv_fun_sum fun k _ => by fun_prop, iteratedDeriv_re_riemannZeta m 0 zero_ne_one,
    Complex.ofReal_zero, Complex.sub_re, Complex.re_sum, mul_sub, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul, mul_sum]
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_pow, Complex.ofReal_re, neg_pow (Real.log _)]

/-- `chapter8Entry19Combination n x` is the real part of the `n`-th derivative of `scaledSum x` at
`0`. -/
private theorem combination_eq (n x : ℕ) :
    chapter8Entry19Combination n x = (iteratedDeriv n (scaledSum x) 0).re := by
  unfold scaledSum
  rw [re_iteratedDeriv_exp_mul (contDiffAt_zero (differentiableOn_sumSubZeta x) n)]
  refine sum_congr rfl fun k hk => ?_
  rw [re_iteratedDeriv_sumSubZeta, neg_one_pow_congr (m := n + k) (n := n - k)
    (by rw [Nat.even_add, Nat.even_sub (mem_range_succ_iff.1 hk)])]
  ring

/-- The inverse of the relation that defines `chapter8Entry19Combination`: up to the sign
`(-1) ^ m`, it gives `chapter8Psi m x` in terms of `chapter8Entry19Combination j x` for `j ≤ m`. -/
private theorem psi_eq (m x : ℕ) : (-1) ^ m * chapter8Psi m x =
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (-Real.log x) ^ k *
      chapter8Entry19Combination (m - k) x := by
  have h : sumSubZeta x = fun s => Complex.exp ((-Real.log x : ℝ) * s) * scaledSum x s := by
    funext s
    rw [scaledSum, ← mul_assoc, ← Complex.exp_add]
    simp
  simp only [combination_eq]
  rw [← re_iteratedDeriv_sumSubZeta, h,
    re_iteratedDeriv_exp_mul (contDiffAt_zero (differentiableOn_scaledSum x) m)]

/-- For `0 < M`, the expansion of `chapter8Entry19Combination n x` with error `O(1 / x ^ M)` as
`x → ∞` through the natural numbers. -/
private theorem combination_sub_expansion_isBigO (n : ℕ) {M : ℕ} (hM : 0 < M) :
    (fun x : ℕ => chapter8Entry19Combination n x - expansion M n x) =O[atTop]
      fun x : ℕ => 1 / (x : ℝ) ^ M := by
  obtain ⟨C, hC⟩ := norm_scaledSum_sub_mainPart_le hM
  have hmono {p q : ℕ} (hpq : p ≤ q) :
      (fun x : ℕ => 1 / (x : ℝ) ^ q) =O[atTop] fun x : ℕ => 1 / (x : ℝ) ^ p := by
    refine .of_norm_eventuallyLE ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have h1 : (fun x : ℕ => chapter8Entry19Combination n x - expansion (2 * M + 1) n x) =O[atTop]
      fun x : ℕ => 1 / (x : ℝ) ^ (2 * M) := by
    refine .of_bound (n ! * C / (1 / 2) ^ n) ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hs := differentiableOn_scaledSum x
    have hm := differentiableOn_mainPart (2 * M + 1) x
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_half_pos
      ((hs.sub hm).diffContOnCl_ball (c := 0) (by rintro s hs rfl; norm_num at hs))
      fun s hs => hC s (by simpa using hs) x hx
    rw [iteratedDeriv_sub (contDiffAt_zero hs n) (contDiffAt_zero hm n),
      iteratedDeriv_mainPart] at h
    rw [combination_eq, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (x : ℝ) ^ (2 * M))]
    refine le_trans ?_ (h.trans_eq (by ring))
    simpa using Complex.abs_re_le_norm
      (iteratedDeriv n (scaledSum x) 0 - expansion (2 * M + 1) n x)
  have h2 : (fun x : ℕ => ∑ q ∈ Ico M (2 * M + 1), n ! * Nat.stirlingFirst q n *
      ((bernoulli (q + 1) : ℚ) : ℝ) / (q + 1)! * (1 / (x : ℝ) ^ q)) =O[atTop]
        fun x : ℕ => 1 / (x : ℝ) ^ M :=
    .fun_sum fun q hq => (hmono (mem_Ico.1 hq).1).const_mul_left _
  refine ((h1.trans (hmono (by omega))).sub h2).congr_left fun x => ?_
  rw [expansion, expansion, ← sum_range_add_sum_Ico _ (by omega : M ≤ 2 * M + 1)]
  simp only [div_mul_div_comm, mul_one]
  ring

/-! ### The two parts of the theorem -/

private theorem combination_isBigO (n : ℕ) :
    (fun x : ℕ => chapter8Entry19Combination n x - chapter8Entry19Approx n x) =O[atTop]
      fun x : ℕ => 1 / (x : ℝ) ^ (n + 3) := by
  refine (combination_sub_expansion_isBigO n (M := n + 3) (by omega)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold expansion chapter8Entry19Approx
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_eq_zero fun q hq => ?_,
    Nat.stirlingFirst_self, Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two,
    stirlingFirst_add_two]
  · simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [Nat.stirlingFirst_eq_zero_of_lt (mem_range.1 hq)]
    simp

/-- For `x ≠ 0`, the function `t ↦ t * ∑ k ≤ m, (-log t) ^ k / k!` has derivative
`(-log x) ^ m / m!` at `x`. -/
private theorem hasDerivAt_mul_sum_neg_log_pow (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => t * ∑ k ∈ range (m + 1), (-Real.log t) ^ k / k !)
      ((-Real.log x) ^ m / m !) x := by
  induction m with
  | zero => simpa using hasDerivAt_id' x
  | succ m ih =>
    have h := (hasDerivAt_id' x).fun_mul
      (((Real.hasDerivAt_log hx).fun_neg.fun_pow (m + 1)).div_const ((m + 1)! : ℝ))
    simp only [sum_range_succ _ (m + 1), mul_add]
    refine (ih.add h).congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- For `1 ≤ x`, the integral of `log t ^ m` over `[1, x]`, up to the sign `(-1) ^ m`. -/
private theorem integral_log_pow (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (-1) ^ m * ∫ t in (1 : ℝ)..x, Real.log t ^ m =
      m ! * (x * (∑ k ∈ range (m + 1), (-Real.log x) ^ k / k !) - 1) := by
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc 1 x) : t ≠ 0 :=
    (one_pos.trans_le (Set.uIcc_of_le hx ▸ ht).1).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_mul_sum_neg_log_pow m (hpos ht))
    (ContinuousOn.intervalIntegrable fun t ht =>
      (((Real.continuousAt_log (hpos ht)).neg.pow m).div_const _).continuousWithinAt)
  have h1 : ∑ k ∈ range (m + 1), (-Real.log 1) ^ k / (k ! : ℝ) = 1 := by
    rw [sum_range_succ', sum_eq_zero fun k _ => by simp]
    simp
  rw [intervalIntegral.integral_div, h1, mul_one, div_eq_iff (by positivity)] at h
  rw [← intervalIntegral.integral_const_mul]
  simp only [← neg_pow]
  rw [h, mul_comm]

private theorem constantApprox_tendsto (m : ℕ) :
    Tendsto (chapter8LogPowerConstantApprox m) atTop (𝓝 (chapter8LogPowerConstant m)) := by
  have h1 (k : ℕ) : Tendsto (fun x : ℕ => (m.choose k : ℝ) * (-Real.log x) ^ k *
      (chapter8Entry19Combination (m - k) x - expansion 1 (m - k) x)) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℕ => Real.log x ^ k * (1 / (x : ℝ) ^ 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_natCast_atTop_atTop
    have h := ((isBigO_refl _ _).mul
      (combination_sub_expansion_isBigO (m - k) one_pos)).trans_tendsto hl
    simpa [neg_pow (Real.log _), mul_assoc] using h.const_mul ((m.choose k : ℝ) * (-1) ^ k)
  have h2 := (tendsto_finsetSum (range (m + 1)) fun k _ => h1 k).const_mul ((-1) ^ m)
  rw [sum_const_zero, mul_zero] at h2
  rw [← tendsto_sub_nhds_zero_iff]
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h3 (k) (hk : k ∈ range (m + 1)) :
      (m.choose k : ℝ) * (-Real.log x) ^ k * expansion 1 (m - k) x =
        m ! * (x * ((-Real.log x) ^ k / k !)) + if k = m then (-Real.log x) ^ m / 2 else 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hk)
    rw [Nat.add_sub_cancel_left, Nat.cast_add_choose, expansion, sum_range_one]
    cases j <;> simp <;> field_simp
  have h4 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  simp only [mul_sub, sum_sub_distrib]
  rw [← psi_eq, sum_congr rfl h3, sum_add_distrib, sum_ite_eq', ite_eq_left (self_mem_range_succ m),
    ← mul_sum, ← mul_sum, neg_pow (Real.log _)]
  unfold chapter8LogPowerConstantApprox chapter8Psi
  rw [pow_succ]
  linear_combination (chapter8LogPowerSum m x - chapter8LogPowerConstant m - Real.log x ^ m / 2 -
    ∫ t in (1 : ℝ)..x, Real.log t ^ m) * h4 +
      (-1) ^ m * integral_log_pow m (by exact_mod_cast hx : (1 : ℝ) ≤ x)

/-- **Ramanujan's asymptotic expansion of a binomial combination of log-power sums.** For natural
numbers $m$ and $x$ let $S_m(x) = \sum_{k=1}^{x} (\log k)^m$, let $c_m = (-1)^m \zeta^{(m)}(0)$,
where $\zeta^{(m)}(0)$ is the $m$-th derivative at $0$ of the real function
$s \mapsto \operatorname{Re} \zeta(s)$, and let $\psi_m(x) = S_m(x) - c_m$. Let $n$ be a natural
number. Then for every $m \le n$,
$$S_m(x) - \int_1^x (\log t)^m \, dt - \frac{(\log x)^m}{2} + (-1)^{m+1} m! \to c_m$$
as $x \to \infty$ through the natural numbers, and
$$\sum_{k=0}^{n} (-1)^{n+k} \binom{n}{k} (\log x)^k \psi_{n-k}(x) = n! \, x -
\frac{B_{n+1}}{(n+1) x^n} - \frac{n B_{n+2}}{2 (n+2) x^{n+1}} -
\frac{n (n + 5/3) B_{n+3}}{8 (n+3) x^{n+2}} + O\left(\frac{1}{x^{n+3}}\right)$$
as $x \to \infty$ through the natural numbers, where $B_j$ are the Bernoulli numbers with
$B_1 = -1/2$.

Proof: Analytic continuation of ζ to `re s > -1` by Euler–Maclaurin, Cauchy estimates for the
remainder's derivatives, and the Euler–Maclaurin tail expansion of the log-power sums.

Proves `Wanted` entry `ramanujan_part1_ch8_entry19_gaussdigamma`.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 8.
-/
theorem ramanujan_part1_ch8_entry19_gaussdigamma (n : ℕ) :
    (∀ m ≤ n,
      Tendsto (chapter8LogPowerConstantApprox m) atTop
        (𝓝 (chapter8LogPowerConstant m))) ∧
      IsBigO atTop
        (fun x : ℕ =>
          chapter8Entry19Combination n x - chapter8Entry19Approx n x)
        (fun x : ℕ => 1 / (x : ℝ) ^ (n + 3)) := by
  exact ⟨fun m _ ↦ constantApprox_tendsto m, combination_isBigO n⟩

end

end Entry19Gaussdigamma

end MathlibExt.Analysis.Ramanujan.Part1Ch8
