/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry4
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 5, Entry 8

Entry 8 from B. C. Berndt, *Ramanujan's Notebooks, Part I* (Springer, 1985):
evaluations of the Eulerian polynomial `chapter5Psi` at `-1` and `1`, and the
two power series for `1 / (Complex.exp z + 1)` in terms of Bernoulli numbers
and Eulerian polynomials.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch5

namespace Entry8Eulerianformula

open scoped Nat Real BigOperators Polynomial ContDiff
open Filter Finset Complex Topology Entry4
open PowerSeries

noncomputable section

def chapter5Entry8BernoulliTerm (z : ℂ) (j : ℕ) : ℂ :=
  (1 - (2 : ℂ) ^ (j + 1)) * (bernoulli (j + 1) : ℂ) * z ^ j /
    ((j + 1).factorial : ℂ)

def chapter5Entry8PsiTerm (z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * chapter5Psi n (1 : ℂ) * z ^ n /
    ((2 : ℂ) ^ (n + 1) * (n.factorial : ℂ))

/-- **No zeros of e^z + 1 in the disc of radius pi.** For every complex number $z$ with
$|z| < \pi$, we have $e^z + 1 \ne 0$. -/
theorem chapter5Entry8_exp_add_one_ne (z : ℂ) (hz : ‖z‖ < Real.pi) :
    Complex.exp z + 1 ≠ 0 := by
  intro h
  have him := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hlog := Complex.log_exp him.1 him.2.le
  rw [eq_neg_of_add_eq_zero_left h, Complex.log_neg_one] at hlog
  simp [← hlog, abs_of_pos Real.pi_pos] at hz

/-- The Eulerian number `A(n, k) = eulerianNumber n k` is zero for `1 ≤ n ≤ k`. -/
private theorem eulerian_vanish (n k : ℕ) : eulerianNumber (n + 1) (n + 1 + k) = 0 := by
  induction n generalizing k with
  | zero => simp [eulerianNumber, Nat.add_comm 1 k]
  | succ n ih => rw [eulerianNumber, Nat.add_assoc _ 1 k, ih]; simp

/-- The differential recurrence of the Eulerian polynomials `Ψₘ = chapter5Psi m`: for every natural
number `m` and complex number `p`, `Ψₘ₊₁(p) = (1 - m p) Ψₘ(p) + p (1 + p) Ψₘ'(p)`. -/
private theorem psi_succ (m : ℕ) (p : ℂ) :
    chapter5Psi (m + 1) p = (1 - m * p) * chapter5Psi m p +
      p * (1 + p) * deriv (chapter5Psi m) p := by
  have hP (n : ℕ) : (chapter5Psi (n + 1) : ℂ → ℂ) =
      fun p => ∑ k ∈ range (n + 1), (eulerianNumber (n + 1) k : ℂ) * (-p) ^ k := rfl
  rcases m with _ | m
  · rw [hP, show chapter5Psi 0 = fun _ : ℂ => (1 : ℂ) from rfl]
    simp [eulerianNumber]
  rw [hP, hP, (HasDerivAt.fun_sum fun k _ => ((hasDerivAt_neg p).fun_pow k).const_mul _).deriv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- the first `n` terms on the right sum to the first `n + 1` terms on the left, less one term
  refine .trans ?_ (Finset.sum_range_induction _ (fun n =>
    ∑ k ∈ range (n + 1), (eulerianNumber (m + 2) k : ℂ) * (-p) ^ k -
      (n + 1) * eulerianNumber (m + 1) n * (-p) ^ n) ?_ _ fun k hk => ?_).symm
  · simp [eulerian_vanish m 0]
  · simp [eulerianNumber.eq_3 0 (m + 1)]
  · rw [Finset.sum_range_succ, eulerianNumber.eq_3 _ (m + 1), Nat.add_sub_add_right]
    push_cast [Nat.cast_sub hk.le]
    cases k <;> simp <;> ring

/-- **Eulerian polynomials at p = -1.** Let $A(n,k)$ be the Eulerian numbers, given by
$A(0,0) = 1$, $A(0,k) = 0$ for $k \ge 1$ and
$A(n+1,k) = (k+1)A(n,k) + (n+1-k)A(n,k-1)$, where the last term is $0$ when $k = 0$, and let
$\Psi_0(p) = 1$ and $\Psi_n(p) = \sum_{k=0}^{n-1} A(n,k)(-p)^k$ for $n \ge 1$. For every natural
number $n$, $\Psi_n(-1) = n!$. -/
theorem chapter5Entry8_psi_neg_one (n : ℕ) :
    chapter5Psi n (-1 : ℂ) = (n.factorial : ℂ) := by
  induction n with
  | zero => unfold chapter5Psi; simp
  | succ n ih =>
    rw [psi_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- The logistic function `x ↦ eˣ / (eˣ + 1)` on the complex numbers. -/
private def logistic (x : ℂ) : ℂ := Complex.exp x / (Complex.exp x + 1)

/-- For a natural number `n` and a complex number `x` with `eˣ + 1 ≠ 0`, the `n`-th derivative of
the logistic function at `x` is `eˣ Ψₙ(eˣ) / (eˣ + 1)ⁿ⁺¹`, where `Ψₙ = chapter5Psi n`. -/
private theorem iteratedDeriv_logistic (n : ℕ) (x : ℂ) (hx : Complex.exp x + 1 ≠ 0) :
    iteratedDeriv n logistic x =
      Complex.exp x * chapter5Psi n (Complex.exp x) / (Complex.exp x + 1) ^ (n + 1) := by
  induction n generalizing x with
  | zero => unfold chapter5Psi; simp [logistic]
  | succ n ih =>
    have hE := Complex.hasDerivAt_exp x
    have hd : Differentiable ℂ (chapter5Psi n : ℂ → ℂ) := by
      unfold chapter5Psi
      split_ifs <;> fun_prop
    have hP : HasDerivAt (fun y => chapter5Psi n (Complex.exp y)) _ x :=
      (hd _).hasDerivAt.comp x hE
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
      (((hE.add_const 1).continuousAt.eventually_ne hx).mono ih),
      ((hE.fun_mul hP).fun_div ((hE.add_const 1).fun_pow (n + 1)) (pow_ne_zero _ hx)).deriv,
      psi_succ]
    field_simp
    push_cast
    ring

/-- The Taylor series of the logistic function at `0`, as a formal power series, times `exp + 1`
is `exp`. -/
private theorem taylor_mul :
    (PowerSeries.mk fun n => iteratedDeriv n logistic 0 / (n ! : ℂ)) * (PowerSeries.exp ℂ + 1) =
      PowerSeries.exp ℂ := by
  have h0 : Complex.exp 0 + 1 ≠ 0 := by norm_num
  ext n
  have hE : ContDiffAt ℂ n Complex.exp 0 := Complex.contDiff_exp.contDiffAt
  have hg : ContDiffAt ℂ n logistic 0 := hE.div (hE.add contDiffAt_const) h0
  have h : (fun x => logistic x * Complex.exp x + logistic x) =ᶠ[nhds 0] Complex.exp :=
    ((hE.continuousAt.add continuousAt_const).eventually_ne h0).mono fun x hx =>
      (mul_add_one _ _).symm.trans (div_mul_cancel₀ _ hx)
  have hL := h.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_add (hg.mul hE) hg, iteratedDeriv_fun_mul hg hE] at hL
  simp only [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero, mul_one] at hL
  rw [mul_add_one, map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, coeff_exp, iteratedDeriv_eq_iterate, map_div₀, map_one, map_natCast]
  refine .trans ?_ (congrArg (· / (n ! : ℂ)) hL)
  rw [add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hf (k : ℕ) : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 hk)]
  field_simp [hf]

/-- For every natural number `n`, the `n`-th Taylor coefficient of the logistic function at `0` is
`(2ⁿ⁺¹ - 1) B'ₙ₊₁ / (n + 1)!`, where `B'ₘ = bernoulli' m` are the Bernoulli numbers with
`B'₁ = 1 / 2`. -/
private theorem taylorCoeff_logistic (n : ℕ) : iteratedDeriv n logistic 0 / (n ! : ℂ) =
    ((2 : ℂ) ^ (n + 1) - 1) * (bernoulli' (n + 1) : ℂ) / ((n + 1)! : ℂ) := by
  set E := PowerSeries.exp ℂ
  set B := bernoulli'PowerSeries ℂ
  have h2 : E ^ 2 = rescale (2 : ℂ) E := by
    simpa using PowerSeries.exp_pow_eq_rescale_exp (A := ℂ) 2
  have hE : E ^ 2 - 1 ≠ 0 := fun h => by simpa [h2, E] using congrArg (coeff 1) h
  have hB : B * (E - 1) = PowerSeries.X * E := bernoulli'PowerSeries_mul_exp_sub_one ℂ
  have hB2 : rescale (2 : ℂ) B * (E ^ 2 - 1) = 2 * PowerSeries.X * E ^ 2 := by
    have h := congrArg (rescale (2 : ℂ)) hB
    rwa [map_mul, map_mul, map_sub, map_one, ← h2, PowerSeries.rescale_X, map_ofNat] at h
  have key : PowerSeries.X * (PowerSeries.mk fun n => iteratedDeriv n logistic 0 / (n ! : ℂ)) =
      rescale (2 : ℂ) B - B :=
    mul_right_cancel₀ hE (by
      linear_combination PowerSeries.X * (E - 1) * taylor_mul - hB2 + (E + 1) * hB)
  have h := congrArg (coeff (n + 1)) key
  rw [coeff_succ_X_mul, coeff_mk, map_sub, coeff_rescale] at h
  rw [h]
  simp only [B, bernoulli'PowerSeries, coeff_mk, map_div₀, map_natCast, eq_ratCast]
  ring

/-- **Eulerian polynomials at p = 1 in terms of Bernoulli numbers.** Let $A(n,k)$ be the Eulerian
numbers, given by $A(0,0) = 1$, $A(0,k) = 0$ for $k \ge 1$ and
$A(n+1,k) = (k+1)A(n,k) + (n+1-k)A(n,k-1)$, where the last term is $0$ when $k = 0$; let
$\Psi_0(p) = 1$ and $\Psi_n(p) = \sum_{k=0}^{n-1} A(n,k)(-p)^k$ for $n \ge 1$, and let $B_m$ be
the Bernoulli numbers. For every integer $n \ge 1$,
$\Psi_n(1) = 2^{n+1}(2^{n+1} - 1)B_{n+1}/(n+1)$. -/
theorem chapter5Entry8_psi_one (n : ℕ) (hn : 1 ≤ n) :
    chapter5Psi n (1 : ℂ) =
      (2 : ℂ) ^ (n + 1) * ((2 : ℂ) ^ (n + 1) - 1) *
        (bernoulli (n + 1) : ℂ) / (n + 1 : ℂ) := by
  have h := taylorCoeff_logistic n
  have h1 : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h2 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [iteratedDeriv_logistic n 0 (by norm_num), Nat.factorial_succ,
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega), Complex.exp_zero, one_add_one_eq_two] at h
  push_cast at h
  field_simp at h ⊢
  exact h

/-- For a complex number `z` with `‖z‖ < π`, the Taylor series of the logistic function at `0`,
evaluated at `-z`, has sum `1 / (eᶻ + 1)`. -/
private theorem hasSum_logistic_neg {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n => iteratedDeriv n logistic 0 / (n ! : ℂ) * (-z) ^ n)
      (1 / (Complex.exp z + 1)) := by
  have hd : DifferentiableOn ℂ logistic (Metric.ball 0 Real.pi) := fun x hx =>
    (Complex.differentiableAt_exp.div (Complex.differentiableAt_exp.add_const 1)
      (chapter5Entry8_exp_add_one_ne x (mem_ball_zero_iff.1 hx))).differentiableWithinAt
  have hv : logistic (-z) = 1 / (Complex.exp z + 1) := by
    rw [logistic, Complex.exp_neg, add_comm (Complex.exp z)]
    field_simp
  rw [← hv]
  refine (Complex.hasSum_taylorSeries_on_ball hd (z := -z) (by simpa using hz)).congr_fun
    fun n => ?_
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **Bernoulli-number expansion of 1/(e^z + 1) in the disc of radius pi.** Let $B_m$ be the
Bernoulli numbers, with $B_1 = -\tfrac{1}{2}$. For every complex number $z$ with $|z| < \pi$, the
series $\sum_{j \ge 0} (1 - 2^{j+1}) B_{j+1} z^j/(j+1)!$ is summable with sum $1/(e^z + 1)$. -/
theorem chapter5Entry8_hasSum_bernoulli (z : ℂ) (hz : ‖z‖ < Real.pi) :
    HasSum (chapter5Entry8BernoulliTerm z)
      (1 / (Complex.exp z + 1)) :=
  (hasSum_logistic_neg hz).congr_fun fun n => by
    unfold chapter5Entry8BernoulliTerm
    rw [taylorCoeff_logistic, bernoulli]
    push_cast
    ring

/-- **Eulerian-polynomial expansion of 1/(e^z + 1) in the disc of radius pi.** Let $A(n,k)$ be the
Eulerian numbers, given by $A(0,0) = 1$, $A(0,k) = 0$ for $k \ge 1$ and
$A(n+1,k) = (k+1)A(n,k) + (n+1-k)A(n,k-1)$, where the last term is $0$ when $k = 0$, and let
$\Psi_0(p) = 1$ and $\Psi_n(p) = \sum_{k=0}^{n-1} A(n,k)(-p)^k$ for $n \ge 1$. For every complex
number $z$ with $|z| < \pi$, the series $\sum_{m \ge 0} (-1)^m \Psi_m(1) z^m/(2^{m+1} m!)$ is
summable with sum $1/(e^z + 1)$. -/
theorem chapter5Entry8_hasSum_psi (z : ℂ) (hz : ‖z‖ < Real.pi) :
    HasSum (chapter5Entry8PsiTerm z)
      (1 / (Complex.exp z + 1)) :=
  (hasSum_logistic_neg hz).congr_fun fun n => by
    unfold chapter5Entry8PsiTerm
    rw [iteratedDeriv_logistic n 0 (by norm_num), Complex.exp_zero, one_add_one_eq_two]
    ring

/-- **Eulerian polynomials at 1 and -1 and two series for 1/(e^z + 1).** Let $A(n,k)$ be the
Eulerian numbers, given by $A(0,0) = 1$, $A(0,k) = 0$ for $k \ge 1$ and
$A(n+1,k) = (k+1)A(n,k) + (n+1-k)A(n,k-1)$, where the last term is $0$ when $k = 0$; let
$\Psi_0(p) = 1$ and $\Psi_n(p) = \sum_{k=0}^{n-1} A(n,k)(-p)^k$ for $n \ge 1$, and let $B_m$ be
the Bernoulli numbers, with $B_1 = -\tfrac{1}{2}$. For every integer $n \ge 1$ and every complex
number $z$ with $|z| < \pi$, we have $e^z + 1 \ne 0$, $\Psi_n(-1) = n!$,
$\Psi_n(1) = 2^{n+1}(2^{n+1} - 1)B_{n+1}/(n+1)$, the series
$\sum_{j \ge 0} (1 - 2^{j+1}) B_{j+1} z^j/(j+1)!$ is summable with sum $1/(e^z + 1)$, and the
series $\sum_{m \ge 0} (-1)^m \Psi_m(1) z^m/(2^{m+1} m!)$ is summable with sum $1/(e^z + 1)$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 5, Entry 8.
-/
theorem ramanujan_part1_ch5_entry8_eulerianformula (n : ℕ) (z : ℂ)
    (hn : 1 ≤ n) (hz : ‖z‖ < Real.pi) :
    Complex.exp z + 1 ≠ 0 ∧
      chapter5Psi n (-1 : ℂ) = (n.factorial : ℂ) ∧
      chapter5Psi n (1 : ℂ) =
        (2 : ℂ) ^ (n + 1) * ((2 : ℂ) ^ (n + 1) - 1) *
          (bernoulli (n + 1) : ℂ) / (n + 1 : ℂ) ∧
      HasSum (chapter5Entry8BernoulliTerm z)
        (1 / (Complex.exp z + 1)) ∧
      HasSum (chapter5Entry8PsiTerm z)
        (1 / (Complex.exp z + 1)) := by
  exact ⟨chapter5Entry8_exp_add_one_ne z hz, chapter5Entry8_psi_neg_one n,
    chapter5Entry8_psi_one n hn, chapter5Entry8_hasSum_bernoulli z hz,
    chapter5Entry8_hasSum_psi z hz⟩

end
end Entry8Eulerianformula
end MathlibExt.Analysis.Ramanujan.Part1Ch5
end
