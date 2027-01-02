/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.PointwiseBounds
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.LargeValues
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.Tail
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Twelfth moment of the Riemann zeta function on the line of real part 5/7

`riemannZeta_twelfth_moment_five_sevenths_le`: for every `ε > 0` there is `C` such that
`∫_0^T |ζ(5/7 + it)|^12 dt ≤ C T^(1+ε)` for every real `T ≥ 1`.

Source, as main records it: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic
Formula for the Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 1. Formalized here.
This formalisation makes no claim of independence or priority.

## Map of the proof

The auxiliary files, in the folder `ZetaTwelfthMomentFiveSevenths/`, use the namespace
`MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal`; the private helpers of this file are in
`MetaMathlibExt`. The subfolder `ExponentPair/` holds the exponential sum estimates. Files are
named below relative to `ZetaTwelfthMomentFiveSevenths/`.

1. *Dyadic segments* (this file). The theorem follows from `twelfth_moment_dyadic`,
   `∫_{U/2}^U |ζ(5/7 + it)|^12 dt ≤ C U^(1+ε)` for every `U ≥ 1`, applied to the segments
   `[a/2, a]` for `a = T, T/2, …, T/2^J`, where `2^J ≤ T < 2^(J+1)`; the segment left over,
   `[0, T/2^(J+1)]`, lies in `[0, 1]`. In `twelfth_moment_dyadic`, a bound of
   `|ζ(5/7 + it)|^12` on `[0, U₁]` covers `U ≤ U₁`, and `dyadic_large` covers `U > U₁`, for a
   large fixed `U₁ ≥ 512`.
2. *Pieces of `ζ`* (this file, `norm_zeta_le_pieces`). For `σ > 0`, `T ≥ 1` and
   `T/2 ≤ t ≤ 3T`, main's `ZetaTwelfthMoment.smooth_truncation` compares `(2^(1-s) - 1) ζ(s)`,
   `s = σ + it`, with the conjugate of the smooth alternating polynomial `polynomialAt σ T t`, up
   to `K₀ T^(-σ)` for an absolute `K₀ > 0`. For `T ≥ 1` and `2^(K+1) ≤ 32 T`,
   `polynomialAt_eq_blocks` (`Blocks.lean`) writes that polynomial as `-1`, plus the dyadic
   blocks `block σ (2^i) t` for `i < K`, plus the tail `tail σ T (2^K) t`. In `dyadic_large`
   this is used at `σ = 5/7` and `T = U/2` with `2^K ≤ U^(7/18) < 2^(K+1)`, and the power mean
   inequality bounds the integral of `|ζ(5/7 + it)|^12` over `[U/2, U]` by a constant times the
   sum of `(U/2) (1 + K₀)^12`, of `K^11` times the twelfth moments of the blocks, and of the
   twelfth moment of the tail.
3. *Blocks* (this file, `block_bound`, for `2^i ≤ U^(7/18)/2` and `U ≥ 512`). For every
   `ε' > 0`, `integral_block_pow_twelve_le` (`LargeValues.lean`) gives: if `V > 0` bounds
   `|block (5/7) M t|` for `t ∈ [U/2 - 1, U + 1]`, with `U ≥ 2`, `M ≥ 1` and `16 M^2 ≤ U`, then
   `∫_{U/2}^U |block (5/7) M t|^12 dt ≤ C U^ε' (U + M^(8/7) V^8)`. It rests on `card_large_le`
   (`LargeValuesCount.lean`): for every `δ > 0` there is `C_δ > 0` such that, for `U ≥ 16`,
   `M ≥ 1`, `16 M^2 ≤ U` and `W > 0`, the number of points of a finite `1`-separated subset of
   `[0, 2U]` where `|block (5/7) M t| ≥ W` is at most
   `C_δ U^δ (M^(8/7) W^(-4) + U M^(-4/7) W^(-12))`; it applies main's large values estimate
   `huxleyBound` to four normalised dyadic pieces of the square of the block. The bound `V`
   comes from `norm_block_le` (`PointwiseBounds.lean`): for every `ε' > 0`,
   `|block (5/7) M t| ≤ C₁ U^(1/8 + ε') M^(-1/7)` for `U ≥ 2`, `1 ≤ M ≤ 2 U^(7/18)` and
   `t ∈ [U/2 - 1, U + 1]`. With `ε' = ε/18` and `V = max(C₁, 1) U^(1/8 + ε') M^(-1/7)`, one has
   `M^(8/7) V^8 = max(C₁, 1)^8 U^(1 + 8ε')`. `norm_block_le` follows by summation by parts from
   bounds for the alternating sums `∑_{a ≤ n < b} (-1)^n n^(-it)` with natural endpoints,
   `M ≤ a ≤ 4M` and `b ≤ 2a`: for `U < 64` the trivial bound; otherwise the trivial bound for
   `a < t^(1/4)`, main's fourth derivative estimate `norm_sum_alternating_log_sq` for
   `t^(1/4) ≤ a < t^(3/8)`, and the exponent pair `(1/11, 3/4)` for `a ≥ t^(3/8)` (item 5).
4. *The tail* (this file, `tail_bound`). `integral_tail_pow_twelve_le` (`Tail.lean`) transfers
   main's critical-line estimate `ZetaTwelfthMoment.polynomial_twelfth_moment_le_log` by Fourier
   inversion of a smooth dyadic profile: `∫_T^{2T} |tail (5/7) T (2^K) t|^12 dt ≤
   C 2^(-18K/7) T^2 (log T)^16` for `T ≥ T₀`. For `U ≥ 2`, `T = U/2 ≥ T₀` and
   `2^(K+1) > U^(7/18)`, this is at most a constant times `U (log U)^16`.
5. *The exponent pair `(1/11, 3/4)`* (`norm_sum_alternating_exponentPair`, `PointwiseBounds.lean`,
   from `norm_sum_alternating_exponentPair_of_chain`, `ExponentPair/Chain.lean`): for natural
   `M ≥ 1` and `B ≤ 2M`, and `t ≥ 1` with `t^(3/8) ≤ 4M` and `M ≤ 16 t^(7/18)`, the alternating
   sum over `M ≤ n < B` is at most `C t^(1/11) M^(29/44) (1 + log t)^k`. Weyl differencing
   (main's `norm_sum_Ico_sq_mul_le_correlations`) with `H = max 1 ⌊M^(15/22) t^(-2/11)⌋`, which
   is at most `8 t^(1/12)`, gives a diagonal term bounded by `M` and, for `1 ≤ h < H`,
   correlations equal, up to a factor `(-1)^h`, to the sums of `e^(i t log(1 + h/n))` over
   `M ≤ n < B - h`. `norm_sum_logRatio_le` (`ExponentPair/Chain.lean`) bounds these by
   `C (1 + log t)^k` times `(th/M)^(2/9) M^(7/18)` plus error terms (the pair `(2/9, 11/18)`).
6. *The pair `(2/9, 11/18)`* (`norm_sum_logRatio_le'`, `ExponentPair/LogRatio.lean`), for natural
   `M ≥ 1`, `B ≤ 2M`, `1 ≤ h ≤ 8 t^(1/12)`, and `t ≥ 1` with `t^(3/8) ≤ 4M` and
   `M ≤ 16 t^(7/18)`. For `log t < 10^4` the trivial bound suffices, and for `B ≤ M` the sum is
   empty. Otherwise `h ≤ M - 1/2` and, with `K = th/(2π)` and `g(x) = (K/h) log(1 + h/x)`,
   process B (`first_B`, `ExponentPair/FirstB.lean`) turns the sum of `e(g(n))` over
   `M ≤ n < B` into the dual sum, over the integers `u` with
   `⌈K/(B'(B' + h))⌉ ≤ u < ⌈K/(A'(A' + h))⌉`, `A' = M - 1/2`, `B' = B - 1/2`, of
   `e(φ(u) + 1/8)/√(g''(X(u)))`, up to the error terms of process B, where `X(u) = dX K h u`
   solves `g'(X(u)) = -u` and `φ = dPhi K h` (`ExponentPair/LogDual.lean`,
   `ExponentPair/DualDiff.lean`). Summation by parts (`norm_dual_sum_le`) and at most five dyadic
   pieces (`norm_sum_dyadic_le`, `ExponentPair/Dyadic.lean`) reduce the dual sum to sums over
   `M' ≤ u < B'' ≤ 2M'`. With `X' = √(K/M')` and `H' = M'^(5/9) X'^(-2/9)`, where
   `h^2 ≤ K/(300 M')`, `M' ≤ X'` and `2 ≤ H' ≤ M'/200` (`cond_block`), `norm_sum_dual_le`
   (`ExponentPair/DualWeyl.lean`) bounds these sums by a constant times `X'^(1/9) M'^(13/18)`
   plus five further terms (the pair `(1/9, 13/18)`). `ExponentPair/LogRatioArith.lean` compares
   all the resulting terms with those of `norm_sum_logRatio_le` by their logarithms.
7. *The pair `(1/9, 13/18)`* (`norm_sum_dual_le`). Weyl differencing again, with `H₀ = ⌊H'⌋`,
   gives a diagonal term bounded by `M'` and, for `1 ≤ r < H₀` (so that `200 r ≤ M'`), the
   conjugates of the sums of `e(φ(u + r) - φ(u))` over `M' ≤ u < B'' - r`. These sums vanish if
   `B'' - r ≤ M'`; otherwise `norm_sum_dual_diff_le` (`ExponentPair/DualSum.lean`, from
   `norm_sum_dual_diff_raw` in `ExponentPair/DualDiff.lean`) bounds them by process B followed by
   the fourth derivative test, `norm_sum_exp_BAAB` (`ExponentPair/BAAB.lean`, the pair
   `(2/7, 4/7)`), applied to a phase of class `C⁴` on `ℝ` that agrees with `φ(u + r) - φ(u)` near
   the interval. Its hypotheses come from `diff_bounds` (`ExponentPair/LogDual.lean`), which for
   `K, u, r > 0`, `h ≥ 0`, `100 r ≤ u` and `h^2 ≤ K/(100 (u + r))` bounds the differences of
   `R₁(X)`, `R₂(X)` and `R₃(X)` which, for `h > 0`, give the second to fourth derivatives of
   `φ(u + r) - φ(u)`, from `Q_bound_at` for the quotient `|3 f'''^2 - f'' f''''| / f''^5`, and
   from a separate positivity argument. `diff_bounds` rests on `dR_bounds`: for `K, x > 0`,
   `h ≥ 0`, `0 ≤ η ≤ 1/100` and `h^2 ≤ η x (x + h)`, the rational functions `R_k` with
   `X^(k)(u) = R_k(X(u))`, `1 ≤ k ≤ 4`, lie at `x` within a factor `1 ± 2η` of the derivatives of
   `√(K/u)` at the `u` with `K/u = x (x + h)`.
8. *General tools* (`ExponentPair/`): truncated Poisson summation `sum_exp_eq_sum_integral`
   (`TruncatedPoisson.lean`), stationary phase `integral_exp_stationary`
   (`StationaryPhase.lean`), process B `sum_exp_processB` (`ProcessB.lean`, from the previous
   two), the fourth derivative test `norm_sum_exp_fourth_deriv` (`FourthDerivative.lean`), the
   `C⁴` regularity and the fourth derivative of a dual phase through the inverse function
   `dual_phase_props` (`InverseDeriv.lean`), phases of class `C^n` on `ℝ` that agree near every
   point of a smaller half-line or interval with a given phase of class `C^n` there, which the
   tools require, `exists_contDiff_extend_Ioi` and `exists_contDiff_extend_Ioo`
   (`Extension.lean`), summation by parts `norm_sum_mul_le` (`Abel.lean`) and monomials in two
   variables `mono` (`Monomial.lean`).
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset
open scoped ComplexConjugate
open MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
open MetaMathlibExt.ZetaTwelfthMoment (polynomialAt smooth_truncation)

/- The twelfth power of `|ζ(5/7 + it)|` is continuous in `t`. -/
private theorem continuous_zeta_pow12 :
    Continuous fun t : ℝ => ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 := by
  have hne : ∀ t : ℝ, (5 / 7 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro t ht
    have hre := congrArg Complex.re ht
    norm_num at hre
  have hcont : Continuous fun t : ℝ => riemannZeta ((5 / 7 : ℂ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (differentiableAt_riemannZeta (hne t)).continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  exact (continuous_norm.comp hcont).pow 12

/- The blocks are continuous in `t`. -/
private theorem continuous_block (σ M : ℝ) : Continuous (block σ M) := by
  unfold block
  fun_prop

/- The tails are continuous in `t`. -/
private theorem continuous_tail (σ T M : ℝ) : Continuous (tail σ T M) := by
  unfold tail
  fun_prop

/- Power mean inequality for three nonnegative reals. -/
private theorem pow12_add_add_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 12 ≤ 3 ^ 11 * (x ^ 12 + y ^ 12 + z ^ 12) := by
  have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3))) (f := ![x, y, z])
    (by intro i _; fin_cases i <;> simp [hx, hy, hz]) 11
  simpa [Fin.sum_univ_three] using h

/- Lower bound for the alternating-series multiplier at real part `5/7`. -/
private theorem norm_two_cpow_sub_one_ge (t : ℝ) :
    (2 : ℝ) ^ ((2 : ℝ) / 7) - 1 ≤ ‖(2 : ℂ) ^ (1 - ((5 / 7 : ℝ) + t * I)) - 1‖ := by
  have h2 : ‖(2 : ℂ) ^ (1 - ((5 / 7 : ℝ) + t * I))‖ = (2 : ℝ) ^ ((2 : ℝ) / 7) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (x := 2) (by norm_num) (1 - ((5 / 7 : ℝ) + t * I))
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at this
    rw [this]
    congr 1
    simp
    norm_num
  have := norm_sub_norm_le ((2 : ℂ) ^ (1 - ((5 / 7 : ℝ) + t * I))) 1
  rw [h2, norm_one] at this
  exact this

/- Pointwise bound of `ζ(5/7 + it)` by the pieces of the smooth alternating polynomial. -/
private theorem norm_zeta_le_pieces {K₀ : ℝ}
    (htr : ∀ σ T t : ℝ, 0 < σ → 1 ≤ T → T / 2 ≤ t → t ≤ 3 * T →
      let s := (σ : ℂ) + t * I
      ‖((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s - conj (polynomialAt σ T t)‖ ≤ K₀ * T ^ (-σ))
    {U t : ℝ} (hU : 1 ≤ U) (ht1 : U / 2 ≤ t) (ht2 : t ≤ 3 * U) {K : ℕ}
    (hK : (2 : ℝ) ^ (K + 1) ≤ 32 * U) :
    ((2 : ℝ) ^ ((2 : ℝ) / 7) - 1) * ‖riemannZeta (5 / 7 + t * I)‖ ≤
      1 + K₀ + ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ + ‖tail (5 / 7) U (2 ^ K) t‖ := by
  have h := htr (5 / 7) U t (by norm_num) hU ht1 ht2
  simp only at h
  have hs : ((5 / 7 : ℝ) : ℂ) + t * I = 5 / 7 + t * I := by push_cast; ring
  have hU1 : U ^ (-(5 / 7 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
  have hK₀ : 0 ≤ K₀ := by
    have := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hpoly : ‖polynomialAt (5 / 7) U t‖ ≤
      1 + ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ + ‖tail (5 / 7) U (2 ^ K) t‖ := by
    rw [polynomialAt_eq_blocks (5 / 7) U t hU K hK]
    calc _ ≤ ‖(-1 : ℂ) + ∑ i ∈ range K, block (5 / 7) (2 ^ i) t‖ +
          ‖tail (5 / 7) U (2 ^ K) t‖ := norm_add_le _ _
      _ ≤ (‖(-1 : ℂ)‖ + ‖∑ i ∈ range K, block (5 / 7) (2 ^ i) t‖) +
          ‖tail (5 / 7) U (2 ^ K) t‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [norm_neg, norm_one]; gcongr; exact norm_sum_le _ _
  have hmul := norm_two_cpow_sub_one_ge t
  rw [hs] at h hmul
  calc ((2 : ℝ) ^ ((2 : ℝ) / 7) - 1) * ‖riemannZeta (5 / 7 + t * I)‖
      ≤ ‖(2 : ℂ) ^ (1 - (5 / 7 + t * I)) - 1‖ * ‖riemannZeta (5 / 7 + t * I)‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = ‖((2 : ℂ) ^ (1 - (5 / 7 + t * I)) - 1) * riemannZeta (5 / 7 + t * I)‖ :=
        (norm_mul _ _).symm
    _ ≤ ‖conj (polynomialAt (5 / 7) U t)‖ + K₀ * U ^ (-(5 / 7 : ℝ)) := by
        have := norm_sub_norm_le (((2 : ℂ) ^ (1 - (5 / 7 + t * I)) - 1) *
          riemannZeta (5 / 7 + t * I)) (conj (polynomialAt (5 / 7) U t))
        linarith
    _ ≤ ‖polynomialAt (5 / 7) U t‖ + K₀ := by
        rw [Complex.norm_conj]
        have := mul_le_of_le_one_right hK₀ hU1
        linarith
    _ ≤ _ := by linarith

/- Twelfth moment of one block below the split point. -/
private theorem block_bound {ε' C₁ C₂ D : ℝ}
    (hC₁ : ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → M ≤ 2 * U ^ (7 / 18 : ℝ) →
      ∀ t ∈ Set.Icc (U / 2 - 1) (U + 1),
        ‖block (5 / 7) M t‖ ≤ C₁ * U ^ (1 / 8 + ε') * M ^ (-(1 / 7) : ℝ))
    (hC₂ : ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → 16 * M ^ 2 ≤ U → ∀ {V : ℝ}, 0 < V →
      (∀ t ∈ Set.Icc (U / 2 - 1) (U + 1), ‖block (5 / 7) M t‖ ≤ V) →
      ∫ t in U / 2..U, ‖block (5 / 7) M t‖ ^ 12 ≤ C₂ * U ^ ε' * (U + M ^ (8 / 7 : ℝ) * V ^ 8))
    (hε' : 0 < ε') (hD : C₁ ≤ D) (hD1 : 1 ≤ D) {U : ℝ} (hU512 : 512 ≤ U) {K i : ℕ}
    (hiK : i + 1 ≤ K) (hK1 : (2 : ℝ) ^ K ≤ U ^ (7 / 18 : ℝ)) :
    ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12 ≤
      max C₂ 0 * (1 + D ^ 8) * U ^ (1 + 9 * ε') := by
  have hUpos : 0 < U := by linarith
  have hU : 1 ≤ U := by linarith
  have hU2 : 2 ≤ U := by linarith
  set M : ℝ := 2 ^ i with hMdef
  have hMpos : 0 < M := by positivity
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hMK : 2 * M ≤ 2 ^ K := by
    rw [hMdef, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hiK
  have hM' : 2 * M ≤ U ^ (7 / 18 : ℝ) := hMK.trans hK1
  have hM2 : M ≤ 2 * U ^ (7 / 18 : ℝ) := by
    have : 0 ≤ U ^ (7 / 18 : ℝ) := by positivity
    linarith
  have h16 : 16 * M ^ 2 ≤ U := by
    have h4 : (4 : ℝ) ≤ U ^ (2 / 9 : ℝ) := by
      have h512 : (512 : ℝ) ^ (2 / 9 : ℝ) = 4 := by
        rw [show (512 : ℝ) = 2 ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h512]
      exact Real.rpow_le_rpow (by norm_num) hU512 (by norm_num)
    have hsplit : (U ^ (7 / 18 : ℝ)) ^ 2 * U ^ (2 / 9 : ℝ) = U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hUpos.le, ← Real.rpow_add hUpos]
      norm_num
    have hsq : (2 * M) ^ 2 ≤ (U ^ (7 / 18 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hM' 2
    have hpos : 0 ≤ (U ^ (7 / 18 : ℝ)) ^ 2 := by positivity
    have h5 : 4 * (U ^ (7 / 18 : ℝ)) ^ 2 ≤ (U ^ (7 / 18 : ℝ)) ^ 2 * U ^ (2 / 9 : ℝ) := by
      nlinarith
    nlinarith
  set V : ℝ := D * U ^ (1 / 8 + ε') * M ^ (-(1 / 7) : ℝ) with hVdef
  have hVpos : 0 < V := by positivity
  have hVb : ∀ t ∈ Set.Icc (U / 2 - 1) (U + 1), ‖block (5 / 7) M t‖ ≤ V := by
    intro t ht
    refine (hC₁ hU2 hM1 hM2 t ht).trans ?_
    have h0 : 0 ≤ U ^ (1 / 8 + ε') * M ^ (-(1 / 7) : ℝ) := by positivity
    rw [hVdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hD h0
  have hK3 := hC₂ hU2 hM1 h16 hVpos hVb
  have hV8 : M ^ (8 / 7 : ℝ) * V ^ 8 = D ^ 8 * U ^ (1 + 8 * ε') := by
    rw [hVdef, mul_pow, mul_pow, ← Real.rpow_natCast (U ^ (1 / 8 + ε')),
      ← Real.rpow_natCast (M ^ (-(1 / 7) : ℝ)), ← Real.rpow_mul hUpos.le,
      ← Real.rpow_mul hMpos.le]
    have hM0 : M ^ (8 / 7 : ℝ) * M ^ (-(1 / 7) * ((8 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hMpos]; norm_num
    have hUe : (1 / 8 + ε') * ((8 : ℕ) : ℝ) = 1 + 8 * ε' := by push_cast; ring
    rw [hUe]
    calc M ^ (8 / 7 : ℝ) * (D ^ 8 * U ^ (1 + 8 * ε') * M ^ (-(1 / 7) * ((8 : ℕ) : ℝ)))
        = (M ^ (8 / 7 : ℝ) * M ^ (-(1 / 7) * ((8 : ℕ) : ℝ))) * (D ^ 8 * U ^ (1 + 8 * ε')) := by
          ring
      _ = D ^ 8 * U ^ (1 + 8 * ε') := by rw [hM0, one_mul]
  rw [hV8] at hK3
  have hUle : U ≤ U ^ (1 + 8 * ε') := by
    conv_lhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hadd : U ^ ε' * U ^ (1 + 8 * ε') = U ^ (1 + 9 * ε') := by
    rw [← Real.rpow_add hUpos]; ring_nf
  have hC2 : C₂ ≤ max C₂ 0 := le_max_left _ _
  have hpos1 : 0 ≤ U ^ ε' * (U + D ^ 8 * U ^ (1 + 8 * ε')) := by positivity
  have hpos2 : 0 ≤ U ^ ε' := by positivity
  have hmax : 0 ≤ max C₂ 0 := le_max_right _ _
  have hstep : U + D ^ 8 * U ^ (1 + 8 * ε') ≤ (1 + D ^ 8) * U ^ (1 + 8 * ε') := by nlinarith
  calc ∫ t in U / 2..U, ‖block (5 / 7) M t‖ ^ 12
      ≤ C₂ * U ^ ε' * (U + D ^ 8 * U ^ (1 + 8 * ε')) := hK3
    _ = C₂ * (U ^ ε' * (U + D ^ 8 * U ^ (1 + 8 * ε'))) := by ring
    _ ≤ max C₂ 0 * (U ^ ε' * (U + D ^ 8 * U ^ (1 + 8 * ε'))) :=
        mul_le_mul_of_nonneg_right hC2 hpos1
    _ ≤ max C₂ 0 * (U ^ ε' * ((1 + D ^ 8) * U ^ (1 + 8 * ε'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hpos2) hmax
    _ = max C₂ 0 * (1 + D ^ 8) * U ^ (1 + 9 * ε') := by rw [← hadd]; ring

/- Twelfth moment of the tail beyond the split point. -/
private theorem tail_bound {C₃ T₀ : ℝ}
    (hC₃ : ∀ {T : ℝ}, T₀ ≤ T → ∀ K : ℕ,
      ∫ t in T..2 * T, ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 ≤
        C₃ * ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * T ^ 2 * Real.log T ^ 16)
    {U : ℝ} (hU₀ : T₀ ≤ U / 2) (hU : 2 ≤ U) {K : ℕ} (hK2 : U ^ (7 / 18 : ℝ) < 2 ^ (K + 1)) :
    ∫ t in U / 2..U, ‖tail (5 / 7) (U / 2) (2 ^ K) t‖ ^ 12 ≤
      max C₃ 0 * 2 ^ ((18 : ℝ) / 7) * U * Real.log U ^ 16 := by
  have hUpos : 0 < U := by linarith
  have h := hC₃ hU₀ K
  rw [show 2 * (U / 2) = U by ring] at h
  have hlow : U ^ (7 / 18 : ℝ) / 2 ≤ (2 : ℝ) ^ K := by
    rw [pow_succ] at hK2; linarith
  have hlowpos : 0 < U ^ (7 / 18 : ℝ) / 2 := by positivity
  have hrp : ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) ≤ 2 ^ ((18 : ℝ) / 7) * U⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos hlowpos hlow (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hUpos.le,
      show (7 / 18 : ℝ) * (-(18 / 7)) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_neg (by norm_num), div_eq_mul_inv, inv_inv, mul_comm]
  have hlog0 : 0 ≤ Real.log (U / 2) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (U / 2) ≤ Real.log U := Real.log_le_log (by positivity) (by linarith)
  have hL : (U / 2) ^ 2 * Real.log (U / 2) ^ 16 ≤ U ^ 2 * Real.log U ^ 16 := by
    have h1 : (U / 2) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : Real.log (U / 2) ^ 16 ≤ Real.log U ^ 16 := pow_le_pow_left₀ hlog0 hlog1 16
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hL0 : 0 ≤ (U / 2) ^ 2 * Real.log (U / 2) ^ 16 := by positivity
  have hC3 : C₃ ≤ max C₃ 0 := le_max_left _ _
  have hmax : 0 ≤ max C₃ 0 := le_max_right _ _
  have hpw : 0 ≤ ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) := by positivity
  calc ∫ t in U / 2..U, ‖tail (5 / 7) (U / 2) (2 ^ K) t‖ ^ 12
      ≤ C₃ * ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * (U / 2) ^ 2 * Real.log (U / 2) ^ 16 := h
    _ = C₃ * (((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * ((U / 2) ^ 2 * Real.log (U / 2) ^ 16)) := by ring
    _ ≤ max C₃ 0 * (((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * ((U / 2) ^ 2 * Real.log (U / 2) ^ 16)) :=
        mul_le_mul_of_nonneg_right hC3 (mul_nonneg hpw hL0)
    _ ≤ max C₃ 0 * ((2 ^ ((18 : ℝ) / 7) * U⁻¹) * (U ^ 2 * Real.log U ^ 16)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hrp hL hL0 (by positivity)) hmax
    _ = max C₃ 0 * 2 ^ ((18 : ℝ) / 7) * U * Real.log U ^ 16 := by
        field_simp

/- The dyadic estimate above the threshold of the large-height regime. -/
private theorem dyadic_large {ε ε' K₀ C₁ C₂ C₃ U₀ D : ℝ} (hε : 0 < ε) (hε' : ε' = ε / 18)
    (htr : ∀ σ T t : ℝ, 0 < σ → 1 ≤ T → T / 2 ≤ t → t ≤ 3 * T →
      let s := (σ : ℂ) + t * I
      ‖((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s - conj (polynomialAt σ T t)‖ ≤ K₀ * T ^ (-σ))
    (hC₁ : ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → M ≤ 2 * U ^ (7 / 18 : ℝ) →
      ∀ t ∈ Set.Icc (U / 2 - 1) (U + 1),
        ‖block (5 / 7) M t‖ ≤ C₁ * U ^ (1 / 8 + ε') * M ^ (-(1 / 7) : ℝ))
    (hC₂ : ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → 16 * M ^ 2 ≤ U → ∀ {V : ℝ}, 0 < V →
      (∀ t ∈ Set.Icc (U / 2 - 1) (U + 1), ‖block (5 / 7) M t‖ ≤ V) →
      ∫ t in U / 2..U, ‖block (5 / 7) M t‖ ^ 12 ≤ C₂ * U ^ ε' * (U + M ^ (8 / 7 : ℝ) * V ^ 8))
    (hC₃ : ∀ {T : ℝ}, U₀ ≤ T → ∀ K : ℕ,
      ∫ t in T..2 * T, ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 ≤
        C₃ * ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * T ^ 2 * Real.log T ^ 16)
    (hD : D = max C₁ 1) {U : ℝ}
    (hlogU : ‖Real.log U ^ (16 : ℝ)‖ ≤ 1 * ‖U ^ (ε / 2)‖) (hU₀ : U₀ ≤ U / 2) (hU512 : 512 ≤ U) :
    ∫ t in U / 2..U, ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 ≤
      ((2 : ℝ) ^ ((2 : ℝ) / 7) - 1)⁻¹ ^ 12 * 3 ^ 11 * ((1 + K₀) ^ 12 +
        2 ^ 12 * (max C₂ 0 * (1 + D ^ 8)) + max C₃ 0 * 2 ^ ((18 : ℝ) / 7)) * U ^ (1 + ε) := by
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hD1 : 1 ≤ D := hD ▸ le_max_right _ _
  have hU : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  set c₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 7) - 1 with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, sub_pos]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  set A : ℝ := 1 + K₀ with hA
  set C₄ : ℝ := max C₂ 0 * (1 + D ^ 8) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  set C₅ : ℝ := max C₃ 0 * 2 ^ ((18 : ℝ) / 7) with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  set E : ℝ := c₀⁻¹ ^ 12 * 3 ^ 11 * (A ^ 12 + 2 ^ 12 * C₄ + C₅) with hE
  have hK₀ : 0 ≤ K₀ := by
    have h := htr 1 1 1 one_pos le_rfl (by norm_num) (by norm_num)
    have := (norm_nonneg _).trans h
    rw [Real.one_rpow, mul_one] at this
    exact this
  have hint : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (5 / 7 + t * I)‖ ^ 12)
      MeasureTheory.volume (U / 2) U := continuous_zeta_pow12.intervalIntegrable _ _
  have hU2 : 2 ≤ U := by linarith
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near
    (Real.one_le_rpow hU (by norm_num : (0 : ℝ) ≤ 7 / 18)) (by norm_num : (1 : ℝ) < 2)
  have hU718 : U ^ (7 / 18 : ℝ) ≤ U := by
    conv_rhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
  have hKsplit : (2 : ℝ) ^ (K + 1) ≤ 32 * (U / 2) := by
    rw [pow_succ]; nlinarith [hK1, hU718]
  have h2 : 1 / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hL1 : 1 ≤ Real.log U := by
    have h := Real.log_le_log (by norm_num) hU512
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hKlog : (K : ℝ) ≤ 2 * Real.log U := by
    have he := Real.log_le_log (by positivity) (hK1.trans hU718)
    rw [Real.log_pow] at he
    nlinarith
  have hLog16 : Real.log U ^ 16 ≤ U ^ (ε / 2) := by
    have h := hlogU
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hUpos.le _), one_mul,
      show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hblock : ∀ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12 ≤
      C₄ * U ^ (1 + 9 * ε') := fun i hi =>
    (block_bound hC₁ hC₂ hε'0 (hD ▸ le_max_left _ _) hD1 hU512 (Finset.mem_range.mp hi)
      hK1).trans_eq
      (by rw [hC₄])
  have htail : ∫ t in U / 2..U, ‖tail (5 / 7) (U / 2) (2 ^ K) t‖ ^ 12 ≤
      C₅ * U * Real.log U ^ 16 :=
    (tail_bound hC₃ hU₀ (by linarith) hK2).trans_eq (by rw [hC₅])
  set c : ℝ := c₀⁻¹ ^ 12 * 3 ^ 11 with hc
  have hc0 : 0 ≤ c := by positivity
  set f₂ : ℝ → ℝ := fun t => (K : ℝ) ^ 11 * ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ ^ 12
    with hf₂
  set f₃ : ℝ → ℝ := fun t => ‖tail (5 / 7) (U / 2) (2 ^ K) t‖ ^ 12 with hf₃
  have hpt : ∀ t ∈ Set.Icc (U / 2) U,
      ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 ≤ c * (A ^ 12 + f₂ t + f₃ t) := by
    intro t ht
    have ht1 : U / 2 / 2 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ 3 * (U / 2) := by linarith [ht.2]
    have h1 := norm_zeta_le_pieces (U := U / 2) (t := t) htr (by linarith) ht1 ht2 hKsplit
    have hS0 : 0 ≤ ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ :=
      sum_nonneg fun i _ => norm_nonneg _
    have hz : ‖riemannZeta (5 / 7 + t * I)‖ ≤
        c₀⁻¹ * (A + ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ +
          ‖tail (5 / 7) (U / 2) (2 ^ K) t‖) := by
      rw [le_inv_mul_iff₀ hc₀pos, hA]
      linarith
    have hpow := pow_sum_le_card_mul_sum_pow (s := range K)
      (f := fun i => ‖block (5 / 7) (2 ^ i) t‖) (fun i _ => norm_nonneg _) 11
    simp only [card_range] at hpow
    calc ‖riemannZeta (5 / 7 + t * I)‖ ^ 12
        ≤ (c₀⁻¹ * (A + ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ +
            ‖tail (5 / 7) (U / 2) (2 ^ K) t‖)) ^ 12 := pow_le_pow_left₀ (norm_nonneg _) hz 12
      _ = c₀⁻¹ ^ 12 * (A + ∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖ +
            ‖tail (5 / 7) (U / 2) (2 ^ K) t‖) ^ 12 := mul_pow _ _ _
      _ ≤ c₀⁻¹ ^ 12 * (3 ^ 11 * (A ^ 12 + (∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖) ^ 12 +
            ‖tail (5 / 7) (U / 2) (2 ^ K) t‖ ^ 12)) :=
          mul_le_mul_of_nonneg_left (pow12_add_add_le hA0 hS0 (norm_nonneg _)) (by positivity)
      _ ≤ c₀⁻¹ ^ 12 * (3 ^ 11 * (A ^ 12 + f₂ t + f₃ t)) := by
          have hf2 : (∑ i ∈ range K, ‖block (5 / 7) (2 ^ i) t‖) ^ 12 ≤ f₂ t := hpow
          have : 0 ≤ c₀⁻¹ ^ 12 := by positivity
          gcongr
      _ = c * (A ^ 12 + f₂ t + f₃ t) := by rw [hc]; ring
  have hbint : ∀ i ∈ range K, IntervalIntegrable (fun t => ‖block (5 / 7) (2 ^ i) t‖ ^ 12)
      MeasureTheory.volume (U / 2) U :=
    fun i _ => ((continuous_block _ _).norm.pow 12).intervalIntegrable _ _
  have hcont₂ : Continuous f₂ := by
    simp only [hf₂]
    have := fun i : ℕ => continuous_block (5 / 7) ((2 : ℝ) ^ i)
    fun_prop
  have hcont₃ : Continuous f₃ := (continuous_tail _ _ _).norm.pow 12
  have hint₂ := hcont₂.intervalIntegrable (μ := MeasureTheory.volume) (U / 2) U
  have hint₃ := hcont₃.intervalIntegrable (μ := MeasureTheory.volume) (U / 2) U
  have hgint : IntervalIntegrable (fun t => c * (A ^ 12 + f₂ t + f₃ t)) MeasureTheory.volume
      (U / 2) U :=
    ((continuous_const.add hcont₂).add hcont₃ |>.const_smul c).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint hgint hpt
  have hval : ∫ t in U / 2..U, c * (A ^ 12 + f₂ t + f₃ t) =
      c * ((U - U / 2) * A ^ 12 + (K : ℝ) ^ 11 *
        (∑ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12) +
        ∫ t in U / 2..U, f₃ t) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (intervalIntegrable_const.add hint₂) hint₃, intervalIntegral.integral_add
      intervalIntegrable_const hint₂, intervalIntegral.integral_const, smul_eq_mul]
    simp only [hf₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hbint]
  have hsum : ∑ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12 ≤
      K * (C₄ * U ^ (1 + 9 * ε')) := by
    refine (Finset.sum_le_sum hblock).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  -- final arithmetic
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK12 : (K : ℝ) ^ 12 ≤ 2 ^ 12 * U ^ (ε / 2) := by
    have h1 : (K : ℝ) ^ 12 ≤ (2 * Real.log U) ^ 12 := pow_le_pow_left₀ hK0 hKlog 12
    have h2 : Real.log U ^ 12 ≤ Real.log U ^ 16 :=
      pow_le_pow_right₀ hL1 (by norm_num)
    calc (K : ℝ) ^ 12 ≤ (2 * Real.log U) ^ 12 := h1
      _ = 2 ^ 12 * Real.log U ^ 12 := by ring
      _ ≤ 2 ^ 12 * U ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (h2.trans hLog16) (by norm_num)
  have hUe1 : U ^ (1 + 9 * ε') * U ^ (ε / 2) = U ^ (1 + ε) := by
    rw [← Real.rpow_add hUpos, hε']; ring_nf
  have hUe2 : U * U ^ (ε / 2) ≤ U ^ (1 + ε) := by
    rw [← Real.rpow_one_add' hUpos.le (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hUpe : 0 ≤ U ^ (1 + 9 * ε') := by positivity
  have hterm1 : (U - U / 2) * A ^ 12 ≤ A ^ 12 * U ^ (1 + ε) := by
    have hA12 : 0 ≤ A ^ 12 := by positivity
    have hpow1 : U ≤ U ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one U]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    calc (U - U / 2) * A ^ 12 ≤ U ^ (1 + ε) * A ^ 12 :=
          mul_le_mul_of_nonneg_right (by linarith) hA12
      _ = A ^ 12 * U ^ (1 + ε) := mul_comm _ _
  have hterm2 : (K : ℝ) ^ 11 * (∑ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12) ≤
      2 ^ 12 * C₄ * U ^ (1 + ε) := by
    calc (K : ℝ) ^ 11 * (∑ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12)
        ≤ (K : ℝ) ^ 11 * (K * (C₄ * U ^ (1 + 9 * ε'))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (K : ℝ) ^ 12 * (C₄ * U ^ (1 + 9 * ε')) := by ring
      _ ≤ (2 ^ 12 * U ^ (ε / 2)) * (C₄ * U ^ (1 + 9 * ε')) :=
          mul_le_mul_of_nonneg_right hK12 (by positivity)
      _ = 2 ^ 12 * C₄ * (U ^ (1 + 9 * ε') * U ^ (ε / 2)) := by ring
      _ = 2 ^ 12 * C₄ * U ^ (1 + ε) := by rw [hUe1]
  have hterm3 : ∫ t in U / 2..U, f₃ t ≤ C₅ * U ^ (1 + ε) := by
    refine htail.trans ?_
    calc C₅ * U * Real.log U ^ 16 ≤ C₅ * U * U ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hLog16 (by positivity)
      _ = C₅ * (U * U ^ (ε / 2)) := by ring
      _ ≤ C₅ * U ^ (1 + ε) := mul_le_mul_of_nonneg_left hUe2 hC₅0
  calc ∫ t in U / 2..U, ‖riemannZeta (5 / 7 + t * I)‖ ^ 12
      ≤ ∫ t in U / 2..U, c * (A ^ 12 + f₂ t + f₃ t) := hmono
    _ = c * ((U - U / 2) * A ^ 12 + (K : ℝ) ^ 11 *
        (∑ i ∈ range K, ∫ t in U / 2..U, ‖block (5 / 7) (2 ^ i) t‖ ^ 12) +
        ∫ t in U / 2..U, f₃ t) := hval
    _ ≤ c * (A ^ 12 * U ^ (1 + ε) + 2 ^ 12 * C₄ * U ^ (1 + ε) + C₅ * U ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1 hterm2) hterm3) hc0
    _ = E * U ^ (1 + ε) := by rw [hE, hc]; ring

/- Twelfth moment on a dyadic segment of heights. -/
private theorem twelfth_moment_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ U : ℝ, 1 ≤ U →
      ∫ t in U / 2..U, ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 ≤ C * U ^ (1 + ε) := by
  set ε' := ε / 18 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨K₀, hK₀, htr⟩ := smooth_truncation
  obtain ⟨C₁, hC₁⟩ := norm_block_le hε'0
  obtain ⟨C₂, hC₂⟩ := integral_block_pow_twelve_le hε'0
  obtain ⟨C₃, U₀, hC₃⟩ := integral_tail_pow_twelve_le
  have hlog := (isLittleO_log_rpow_rpow_atTop (16 : ℝ) (show 0 < ε / 2 by positivity)).bound
    zero_lt_one
  rw [Filter.eventually_atTop] at hlog
  obtain ⟨U₂, hU₂⟩ := hlog
  set U₁ : ℝ := max (max (2 * U₀) U₂) 512 with hU₁
  set c₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 7) - 1 with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, sub_pos]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  set A : ℝ := 1 + K₀ with hA
  set D : ℝ := max C₁ 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set C₄ : ℝ := max C₂ 0 * (1 + D ^ 8) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  set C₅ : ℝ := max C₃ 0 * 2 ^ ((18 : ℝ) / 7) with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U₁)).exists_bound_of_continuousOn
    continuous_zeta_pow12.continuousOn
  set E : ℝ := c₀⁻¹ ^ 12 * 3 ^ 11 * (A ^ 12 + 2 ^ 12 * C₄ + C₅) with hE
  refine ⟨max (max B 0) E, fun U hU => ?_⟩
  have hUpos : 0 < U := by linarith
  have hint : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (5 / 7 + t * I)‖ ^ 12)
      MeasureTheory.volume (U / 2) U := continuous_zeta_pow12.intervalIntegrable _ _
  have hpow1 : U ≤ U ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  by_cases hUU : U ≤ U₁
  · -- bounded range
    have hle : ∫ t in U / 2..U, ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 ≤ ∫ _t in U / 2..U, max B 0 := by
      refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        fun t ht => ?_
      have htU : t ∈ Set.Icc (0 : ℝ) U₁ := ⟨by linarith [ht.1], ht.2.trans hUU⟩
      have hmt := hB t htU
      rw [Real.norm_of_nonneg (by positivity)] at hmt
      exact hmt.trans (le_max_left B 0)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    refine hle.trans ?_
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    calc (U - U / 2) * max B 0 ≤ U * max B 0 := by nlinarith
      _ ≤ U ^ (1 + ε) * max B 0 := mul_le_mul_of_nonneg_right hpow1 hB0
      _ = max B 0 * U ^ (1 + ε) := mul_comm _ _
      _ ≤ max (max B 0) E * U ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · replace hUU : U₁ < U := lt_of_not_ge hUU
    have hU₀ : U₀ ≤ U / 2 := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans hUU.le
      linarith
    have hU₂' : U₂ ≤ U := ((le_max_right _ _).trans (le_max_left _ _)).trans hUU.le
    have hU512 : 512 ≤ U := (le_max_right _ _).trans hUU.le
    have h := dyadic_large hε hε' htr hC₁ hC₂ hC₃ hD (hU₂ U hU₂') hU₀ hU512
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_max_right _ _

/-- **Twelfth moment of the Riemann zeta function on the line of real part 5/7.** For every
$\varepsilon > 0$ there is a constant $C$ such that for every real $T \ge 1$,
$$\int_0^T |\zeta(5/7 + it)|^{12} \, dt \le C T^{1+\varepsilon}.$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 1 (`integers-2026-A70-lem-1`). -/
public theorem riemannZeta_twelfth_moment_five_sevenths_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 ≤ C * T ^ (1 + ε) := by
  obtain ⟨C, hC⟩ := twelfth_moment_dyadic hε
  set f : ℝ → ℝ := fun t => ‖riemannZeta (5 / 7 + t * I)‖ ^ 12 with hf
  have hfc : Continuous f := continuous_zeta_pow12
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  set B₀ := ∫ t in (0 : ℝ)..1, f t with hB₀def
  have hB₀ : 0 ≤ B₀ := intervalIntegral.integral_nonneg zero_le_one fun t _ => hf0 t
  refine ⟨B₀ + 2 * max C 0, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near hT (by norm_num : (1 : ℝ) < 2)
  set a : ℕ → ℝ := fun k => T / 2 ^ (J + 1) * 2 ^ k with ha
  have hapos : ∀ k, 0 < a k := fun k => by positivity
  have ha0 : a 0 ≤ 1 := by
    simp only [ha, pow_zero, mul_one]
    rw [div_le_one (by positivity)]; exact hJ2.le
  have haJ : a (J + 1) = T := by
    simp only [ha]; field_simp
  have hsucc : ∀ k, a (k + 1) = 2 * a k := fun k => by simp only [ha]; rw [pow_succ]; ring
  have hint : ∀ x y : ℝ, IntervalIntegrable f MeasureTheory.volume x y :=
    fun x y => hfc.intervalIntegrable x y
  have hfirst : ∫ t in (0 : ℝ)..a 0, f t ≤ B₀ :=
    intervalIntegral.integral_mono_interval le_rfl (hapos 0).le ha0
      (Filter.Eventually.of_forall hf0) (hint 0 1)
  have hsum : ∫ t in a 0..T, f t = ∑ k ∈ range (J + 1), ∫ t in a k..a (k + 1), f t := by
    rw [← haJ]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint _ _).symm
  have hTε : 0 ≤ T ^ ε := by positivity
  have hpiece : ∀ k ∈ range (J + 1), ∫ t in a k..a (k + 1), f t ≤ max C 0 * T ^ ε * a (k + 1) := by
    intro k hk
    have hk' : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hU1 : 1 ≤ a (k + 1) := by
      simp only [ha]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc (2 : ℝ) ^ (J + 1) ≤ 2 ^ J * 2 ^ (k + 1) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ T * 2 ^ (k + 1) := mul_le_mul_of_nonneg_right hJ1 (by positivity)
    have hUT : a (k + 1) ≤ T := by
      rw [← haJ]; simp only [ha]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have h := hC (a (k + 1)) hU1
    rw [hsucc k, mul_div_cancel_left₀ _ (two_ne_zero)] at h
    rw [hsucc k]
    have hUpos : 0 < 2 * a k := by linarith [hapos k]
    have hpow : (2 * a k) ^ (1 + ε) ≤ T ^ ε * (2 * a k) := by
      rw [Real.rpow_add hUpos, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hUpos.le (by rw [← hsucc k]; exact hUT) hε.le) hUpos.le
    calc ∫ t in a k..2 * a k, f t ≤ C * (2 * a k) ^ (1 + ε) := h
      _ ≤ max C 0 * (2 * a k) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (T ^ ε * (2 * a k)) :=
          mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ = max C 0 * T ^ ε * (2 * a k) := by ring
  have hgeo : ∑ k ∈ range (J + 1), a (k + 1) ≤ 2 * T := by
    have hg : ∀ n : ℕ, ∑ k ∈ range n, a (k + 1) = 2 * a n - 2 * a 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, hsucc n]; ring
    rw [hg, haJ]
    linarith [hapos 0]
  have hmid : ∫ t in a 0..T, f t ≤ 2 * max C 0 * T ^ (1 + ε) := by
    rw [hsum]
    calc ∑ k ∈ range (J + 1), ∫ t in a k..a (k + 1), f t
        ≤ ∑ k ∈ range (J + 1), max C 0 * T ^ ε * a (k + 1) := Finset.sum_le_sum hpiece
      _ = max C 0 * T ^ ε * ∑ k ∈ range (J + 1), a (k + 1) := by rw [Finset.mul_sum]
      _ ≤ max C 0 * T ^ ε * (2 * T) :=
          mul_le_mul_of_nonneg_left hgeo (mul_nonneg (le_max_right _ _) hTε)
      _ = 2 * max C 0 * (T ^ ε * T) := by ring
      _ = 2 * max C 0 * T ^ (1 + ε) := by
          rw [Real.rpow_add hTpos, Real.rpow_one, mul_comm (T ^ ε)]
  have hT1 : 1 ≤ T ^ (1 + ε) := Real.one_le_rpow hT (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (a 0)) (hint (a 0) T)]
  calc (∫ t in (0 : ℝ)..a 0, f t) + ∫ t in a 0..T, f t
      ≤ B₀ + 2 * max C 0 * T ^ (1 + ε) := add_le_add hfirst hmid
    _ ≤ B₀ * T ^ (1 + ε) + 2 * max C 0 * T ^ (1 + ε) := by
        have := mul_le_mul_of_nonneg_left hT1 hB₀
        linarith
    _ = (B₀ + 2 * max C 0) * T ^ (1 + ε) := by ring

end

end MetaMathlibExt
