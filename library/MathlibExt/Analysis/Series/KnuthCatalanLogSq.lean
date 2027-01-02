/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

section

open scoped BigOperators

namespace MetaMathlibExt

/-!
# Knuth Catalan log-squared generating function

For a real number `x` with `|x| ≤ 1 / 4`, the series `∑ C(2 n, n) (H_{2 n - 1} - H_n) x ^ n / n`
over `n ≥ 1` converges absolutely, and its sum is `(log (∑ Cₙ x ^ n)) ^ 2`. Here `C(2 n, n)` is a
central binomial coefficient, `Cₙ` is the `n`-th Catalan number and `H_n = 1 + 1 / 2 + ⋯ + 1 / n`.

The first part of the proof takes place in `ℝ⟦X⟧`, with `S = ∑ Cₙ Xⁿ`, `B = ∑ C(2 n, n) Xⁿ` and
`L = ∑ C(2 n, n) / (2 n) Xⁿ`, where `L` has constant term `0`. Write `'` for the formal derivative.
The equations `S = 1 + X S ^ 2` and `B = S + X S'` give `B = 1 + 2 X S B`, and this gives
`(1 - 4 X) B ^ 2 = 1`, `L' = S B` and `S' = S L'`. The recurrence for the central binomial
coefficients is `(1 - 4 X) B' = 2 B`. Hence `(1 - 4 X) (L B)' = S + 2 L B`, a recurrence for the
coefficients of `L B`, which shows that they are `C(2 n, n) (H_{2 n} - H_n)`. Those of `L ^ 2` then
follow from `X (L ^ 2)' = L B - L`.

The second part evaluates these series at real numbers. The coefficients of `S` and `L` are at most
`Cₙ` in absolute value, and the series `∑ Cₙ / 4 ^ n` converges because its terms telescope. So `S`
and `L` converge absolutely and have continuous sums for `|x| ≤ 1 / 4`, and they can be
differentiated term by term for `|x| < 1 / 4`. There `S' = S L'` implies `S(x) = exp (L(x))`, and by
continuity this holds for `|x| ≤ 1 / 4`. So `(log S(x)) ^ 2 = L(x) ^ 2`, and by the Cauchy product
`L(x) ^ 2` is the sum of the series `L ^ 2` at `x`.
-/

open PowerSeries

private lemma succ_mul_centralBinom_succ (n : ℕ) :
    ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private lemma succ_mul_catalan (n : ℕ) : ((n : ℝ) + 1) * catalan n = Nat.centralBinom n := by
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

/-! ### Formal power series -/

/-- The generating series `∑ Cₙ Xⁿ` of the Catalan numbers, with real coefficients. -/
private noncomputable def S : ℝ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℝ) catalanSeries

/-- The generating series `∑ C(2 n, n) Xⁿ` of the central binomial coefficients. -/
private noncomputable def B : ℝ⟦X⟧ := .mk fun n => (Nat.centralBinom n : ℝ)

/-- The series `∑ C(2 n, n) / (2 n) Xⁿ`. Its constant term is `1 / 0`, which is `0` in Lean. -/
private noncomputable def L : ℝ⟦X⟧ := .mk fun n => (Nat.centralBinom n : ℝ) / (2 * n)

private lemma coeff_S (n : ℕ) : coeff n S = catalan n := by simp [S]

private lemma coeff_B (n : ℕ) : coeff n B = Nat.centralBinom n := coeff_mk _ _

private lemma coeff_L (n : ℕ) : coeff n L = (Nat.centralBinom n : ℝ) / (2 * n) := coeff_mk _ _

private lemma coeff_X_mul_derivative (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma S_eq : S = 1 + X * S ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [S]
  linear_combination -h

private lemma derivative_S_eq : d⁄dX S = S ^ 2 + 2 * X * S * d⁄dX S := by
  have h := congrArg (d⁄dX) S_eq
  simp only [map_add, Derivation.leibniz, derivative_one, derivative_pow, derivative_X,
    smul_eq_mul] at h
  push_cast at h
  linear_combination h

private lemma B_eq : B = 1 + 2 * X * S * B := by
  have h : B = S + X * d⁄dX S := by
    ext n
    rw [map_add, coeff_X_mul_derivative, coeff_S, coeff_B]
    linear_combination -succ_mul_catalan n
  linear_combination (1 - 2 * X * S) * h + X * derivative_S_eq + S_eq

private lemma derivative_L : d⁄dX L = S * B := by
  ext n
  have h := congrArg (coeff (n + 1)) B_eq
  rw [map_add, coeff_one, ite_eq_right n.succ_ne_zero, zero_add, mul_assoc, mul_assoc,
    coeff_ofNat_mul, coeff_succ_X_mul, coeff_B] at h
  rw [coeff_derivative, coeff_L, h]
  push_cast
  field_simp

private lemma derivative_S : d⁄dX S = S * d⁄dX L := by
  rw [derivative_L]
  linear_combination B * derivative_S_eq - d⁄dX S * B_eq

private lemma sq_mul_B : (1 - 4 * X) * B ^ 2 = 1 := by
  linear_combination (B * (1 - 2 * X * S) + 1) * B_eq + 4 * X * B ^ 2 * S_eq

private lemma derivative_B : (1 - 4 * X) * d⁄dX B = 2 * B := by
  ext n
  simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_ofNat_mul, coeff_X_mul_derivative,
    coeff_derivative, coeff_B]
  linear_combination succ_mul_centralBinom_succ n

/-- The coefficient of `Xⁿ` in `L * B` is `C(2 n, n) (H_{2 n} - H_n)`. -/
private lemma coeff_L_mul_B (n : ℕ) :
    coeff n (L * B) = Nat.centralBinom n * ((harmonic (2 * n) : ℝ) - harmonic n) := by
  have h : (1 - 4 * X) * d⁄dX (L * B) = S + 2 * (L * B) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination L * derivative_B + (1 - 4 * X) * B * derivative_L + S * sq_mul_B
  induction n with
  | zero => simp [L]
  | succ n ih =>
    replace h := congrArg (coeff n) h
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_ofNat_mul,
      coeff_X_mul_derivative, coeff_derivative, coeff_S, ih] at h
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    field_simp
    linear_combination 2 * (n + 1) * (2 * n + 1) * h + 2 * (2 * n + 1) * succ_mul_catalan n -
      (2 * (n + 1) * (2 * n + 1) * ((harmonic (2 * n) : ℝ) - harmonic n) + 1) *
        succ_mul_centralBinom_succ n

/-- For `n ≥ 1`, the coefficient of `Xⁿ` in `L ^ 2` is `C(2 n, n) (H_{2 n - 1} - H_n) / n`. The
statement has `n + 1` in place of `n`. -/
private lemma coeff_L_sq (n : ℕ) : coeff (n + 1) (L ^ 2) = Nat.centralBinom (n + 1) *
    ((harmonic (2 * (n + 1) - 1) : ℝ) - harmonic (n + 1)) / (n + 1) := by
  have h : X * d⁄dX (L ^ 2) = L * B - L := by
    rw [derivative_pow, derivative_L]
    push_cast
    linear_combination (-L) * B_eq
  replace h := congrArg (coeff (n + 1)) h
  rw [coeff_X_mul_derivative, map_sub, coeff_L_mul_B, coeff_L,
    show 2 * (n + 1) = 2 * n + 1 + 1 by ring, harmonic_succ (2 * n + 1)] at h
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, eq_div_iff (by positivity)]
  push_cast at h
  linear_combination h

/-! ### Values at real numbers -/

/-- The sum `∑ fₙ x ^ n` of a formal power series `f` at a real number `x`. It is `0` in Lean if the
series does not converge absolutely. -/
private noncomputable def ev (f : ℝ⟦X⟧) (x : ℝ) : ℝ := ∑' n, coeff n f * x ^ n

/-- Cauchy product: if the series of `f` and `g` converge absolutely at `x`, then the series of
`f * g` converges absolutely at `x`, and its sum is the product of their sums. -/
private lemma ev_mul {f g : ℝ⟦X⟧} {x : ℝ} (hf : Summable fun n => ‖coeff n f * x ^ n‖)
    (hg : Summable fun n => ‖coeff n g * x ^ n‖) :
    HasSum (fun n => coeff n (f * g) * x ^ n) (ev f x * ev g x) := by
  have h (n : ℕ) : coeff n (f * g) * x ^ n = ∑ kl ∈ Finset.antidiagonal n,
      (coeff kl.1 f * x ^ kl.1) * (coeff kl.2 g * x ^ kl.2) := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
    ring
  simp only [h, ev]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum

/-- The series `∑ Cₙ / 4 ^ n` converges: its terms are `2 (w n - w (n + 1))` with
`w n = C(2 n, n) / 4 ^ n`, so its partial sums are at most `2`. -/
private lemma summable_catalan : Summable fun n : ℕ => (catalan n : ℝ) * (1 / 4) ^ n := by
  let w (n : ℕ) : ℝ := Nat.centralBinom n * (1 / 4) ^ n
  have hw (n : ℕ) : (catalan n : ℝ) * (1 / 4) ^ n = 2 * (w n - w (n + 1)) := by
    refine mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) ?_
    linear_combination (1 / 4) ^ n * (succ_mul_catalan n + succ_mul_centralBinom_succ n / 2)
  refine summable_of_sum_range_le (c := 2) (fun n => by positivity) fun n => ?_
  have h : 0 ≤ w n := by positivity
  have h0 : w 0 = 1 := by simp [w]
  simp only [hw, ← Finset.mul_sum, Finset.sum_range_sub', h0]
  linarith

/-- For every `n`, the coefficient of `Xⁿ` in `f` is at most `Cₙ` in absolute value. -/
private def CatalanBounded (f : ℝ⟦X⟧) : Prop := ∀ n, ‖coeff n f‖ ≤ catalan n

private lemma catalanBounded_S : CatalanBounded S := fun n => by rw [coeff_S, Real.norm_natCast]

private lemma catalanBounded_L : CatalanBounded L := fun n => by
  rw [coeff_L, Real.norm_of_nonneg (by positivity), ← succ_mul_catalan]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith

private lemma norm_term_le {f : ℝ⟦X⟧} (hf : CatalanBounded f) {x : ℝ} (hx : ‖x‖ ≤ 1 / 4)
    (n : ℕ) : ‖coeff n f * x ^ n‖ ≤ catalan n * (1 / 4) ^ n := by
  rw [norm_mul, norm_pow]
  gcongr
  exact hf n

private lemma summable_term {f : ℝ⟦X⟧} (hf : CatalanBounded f) {x : ℝ} (hx : ‖x‖ ≤ 1 / 4) :
    Summable fun n => ‖coeff n f * x ^ n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hf hx) summable_catalan

private lemma continuousOn_ev {f : ℝ⟦X⟧} (hf : CatalanBounded f) :
    ContinuousOn (ev f) (Metric.closedBall 0 (1 / 4)) :=
  continuousOn_tsum (fun n => by fun_prop) summable_catalan fun n _ hx =>
    norm_term_le hf (mem_closedBall_zero_iff.1 hx) n

private lemma norm_coeff_derivative_le {f : ℝ⟦X⟧} (hf : CatalanBounded f) (n : ℕ) :
    ‖coeff n (d⁄dX f)‖ ≤ 4 ^ (n + 1) := by
  rw [coeff_derivative, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  calc ‖coeff (n + 1) f‖ * (n + 1) ≤ catalan (n + 1) * ((n + 1 : ℕ) + 1) := by
        gcongr
        exacts [hf _, by simp]
    _ = Nat.centralBinom (n + 1) := by rw [mul_comm, succ_mul_catalan]
    _ ≤ 4 ^ (n + 1) := by exact_mod_cast Nat.centralBinom_le_four_pow (n + 1)

/-- If every coefficient of `f` is at most the corresponding Catalan number in absolute value and
`|x| < 1 / 4`, then the series of `d⁄dX f` converges absolutely at `x`, and its sum is the
derivative of `ev f` at `x`. -/
private lemma hasDerivAt_ev {f : ℝ⟦X⟧} (hf : CatalanBounded f) {x : ℝ} (hx : ‖x‖ < 1 / 4) :
    Summable (fun n => ‖coeff n (d⁄dX f) * x ^ n‖) ∧ HasDerivAt (ev f) (ev (d⁄dX f) x) x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hxr
  have hx' : x ∈ Metric.ball 0 r := mem_ball_zero_iff.2 hxr
  have hs : Summable fun n : ℕ => 4 * (4 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Metric.ball 0 r) :
      ‖coeff n (d⁄dX f) * y ^ n‖ ≤ 4 * (4 * r) ^ n := by
    rw [mem_ball_zero_iff] at hy
    calc ‖coeff n (d⁄dX f) * y ^ n‖ ≤ 4 ^ (n + 1) * r ^ n := by
          rw [norm_mul, norm_pow]
          gcongr
          exact norm_coeff_derivative_le hf n
      _ = 4 * (4 * r) ^ n := by ring
  refine ⟨.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n x hx') hs, ?_⟩
  have hd : HasDerivAt (fun y => ∑' n, coeff (n + 1) f * y ^ (n + 1)) (ev (d⁄dX f) x) x := by
    refine hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
      (convex_ball 0 r).isPreconnected (fun n y _ => ?_) hb (Metric.mem_ball_self hr0) (by simp) hx'
    simpa [coeff_derivative, mul_assoc] using
      (hasDerivAt_pow (n + 1) y).const_mul (coeff (n + 1) f)
  refine (hd.const_add (coeff 0 f)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
  rw [ev, (summable_term hf ((mem_ball_zero_iff.1 hy).trans hr).le).of_norm.tsum_eq_zero_add,
    pow_zero, mul_one]

/-- If `|x| ≤ 1 / 4`, then the sum of `S` at `x` is the exponential of the sum of `L` at `x`. -/
private lemma ev_S_eq_exp {x : ℝ} (hx : ‖x‖ ≤ 1 / 4) : ev S x = Real.exp (ev L x) := by
  have hd (y : ℝ) (hy : y ∈ Metric.ball 0 (1 / 4)) :
      HasDerivAt (fun t => ev S t * Real.exp (-ev L t)) 0 y := by
    rw [mem_ball_zero_iff] at hy
    obtain ⟨-, hS⟩ := hasDerivAt_ev catalanBounded_S hy
    obtain ⟨hL', hL⟩ := hasDerivAt_ev catalanBounded_L hy
    have h : ev (d⁄dX S) y = ev S y * ev (d⁄dX L) y := by
      rw [derivative_S]
      exact (ev_mul (summable_term catalanBounded_S hy.le) hL').tsum_eq
    exact (hS.fun_mul hL.fun_neg.exp).congr_deriv (by rw [h]; ring)
  have h0 (f : ℝ⟦X⟧) : ev f 0 = coeff 0 f := by simp [ev, zero_pow_eq]
  have h : Set.EqOn (fun t => ev S t * Real.exp (-ev L t)) (fun _ => 1)
      (Metric.ball 0 (1 / 4)) := fun y hy => by
    refine (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy (Metric.mem_ball_self (by norm_num))).trans ?_
    simp [h0, coeff_S, coeff_L]
  have h1 : ev S x * Real.exp (-ev L x) = 1 := h.of_subset_closure
    ((continuousOn_ev catalanBounded_S).mul (continuousOn_ev catalanBounded_L).neg.rexp)
    continuousOn_const Metric.ball_subset_closedBall (closure_ball _ (by norm_num)).ge
    (mem_closedBall_zero_iff.2 hx)
  rwa [Real.exp_neg, mul_inv_eq_one₀ (Real.exp_ne_zero _)] at h1

/--
**Knuth's identity in harmonic-number notation.** Let $x$ be a real number with
$|x| \le 1/4$. Write $H_k = \sum_{j=1}^{k} \frac{1}{j}$ for the $k$-th harmonic number and $C_n$
for the $n$-th Catalan number. Then the series
$$\sum_{n=1}^{\infty} \binom{2n}{n} \left(H_{2n-1} - H_n\right) \frac{x^n}{n}$$
converges absolutely, and its sum is $\left(\log \sum_{n=0}^{\infty} C_n x^n\right)^2$.
-/
theorem knuth_catalan_log_sq_canonical (x : ℝ) (hx : |x| ≤ 1 / 4) :
  HasSum
    (fun n : ℕ => (Nat.centralBinom (n + 1) : ℝ) *
      (((harmonic (2 * (n + 1) - 1) : ℚ) : ℝ) - ((harmonic (n + 1) : ℚ) : ℝ)) *
      x ^ (n + 1) / ((n : ℝ) + 1))
    ((Real.log (∑' n : ℕ, (catalan n : ℝ) * x ^ n)) ^ 2) := by
  have hL := summable_term catalanBounded_L hx
  have hS : ∑' n : ℕ, (catalan n : ℝ) * x ^ n = Real.exp (ev L x) := by
    simpa [ev, coeff_S] using ev_S_eq_exp hx
  have h0 : constantCoeff L = 0 := by simp [L]
  have h := (hasSum_nat_add_iff' 1).2 (ev_mul hL hL)
  rw [hS, Real.log_exp, sq]
  simpa [← sq L, coeff_L_sq, h0, mul_div_right_comm] using h

/--
**Knuth's identity for central binomial coefficients and harmonic numbers.** Let $x$ be a real
number with $|x| \le 1/4$, and let $C_n$ denote the $n$-th Catalan number. Then the series
$$\sum_{n=1}^{\infty} \binom{2n}{n}
\left(\sum_{j=1}^{2n-1} \frac{1}{j} - \sum_{j=1}^{n} \frac{1}{j}\right) \frac{x^n}{n}$$
converges absolutely, and its sum is $\left(\log \sum_{n=0}^{\infty} C_n x^n\right)^2$.

Proves `Wanted` entry `knuth_catalan_log_sq`.

Source: Hongwei Chen, "Interesting Series Associated with Central Binomial Coefficients, Catalan
Numbers and Harmonic Numbers", Journal of Integer Sequences 19 (2016), Article 16.1.5, Theorem
`eq:k_gf`, lines 229-234, <https://cs.uwaterloo.ca/journals/JIS/VOL19/Chen/chen21.tex>.
-/
theorem knuth_catalan_log_sq (x : ℝ) (hx : |x| ≤ 1 / 4) :
  HasSum
    (fun n : ℕ => (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) *
      ((∑ k ∈ Finset.range (2 * (n + 1) - 1), ((k : ℝ) + 1)⁻¹) -
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)⁻¹)) *
      x ^ (n + 1) / ((n : ℝ) + 1))
    ((Real.log (∑' n : ℕ, (catalan n : ℝ) * x ^ n)) ^ 2) := by
  simpa [harmonic, Nat.centralBinom_eq_two_mul_choose] using knuth_catalan_log_sq_canonical x hx

end MetaMathlibExt
end
