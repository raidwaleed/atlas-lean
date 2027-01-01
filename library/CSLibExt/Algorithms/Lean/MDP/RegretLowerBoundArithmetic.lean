/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic of the regret lower bound with a given diameter

The regret lower bound for processes with diameter at most $D$ can be proved with two families of
processes. For $D \le 49$ one state-action pair has a larger mean reward than the others (the reward
needle); for $D \ge 50$ one pair leads with a larger probability to a state of reward $1$ (the
transition needle). For each family an explicit expression in the parameters bounds the regret from
below. This module chooses the parameters and shows that the two expressions are at least
$0.015\sqrt{DSAT}$.

* `exists_shiftCount` and `le_pow_of_pow_twenty_le`: $B$ shift actions with $5B \le A$ and
  $A \le B^4$. When $S^{20} \le A^D$, which is the condition $D \ge 20 \log_A S$, every node of
  a routing graph on at most $S$ nodes is reached in at most $L = \lceil D/5 \rceil$ shift moves.
* `le_rewardNeedleBound`: the reward case, with $N = S(A - B)$ candidate pairs, the gap
  $\varepsilon = \frac14\sqrt{N/T}$ and $\kappa = 6\varepsilon^2$.
* `le_transitionNeedleBound`: the transition case, with $N = k(A - B)$ candidate pairs, the
  return probability $\delta = 1/D'$, the gap $\frac{9}{20}\sqrt{N/(T D')}$ and the chi-square
  bound $\kappa$.

## Proof

In the reward case the expression equals $\frac14\sqrt{NT}\,(1 - 1/N - \sqrt3/4)$, at least
$0.1386\sqrt{NT}$, and $N \ge \frac45 SA$ with $D \le 49$ gives the claim. In the transition case
let $y = \sqrt{N T D'}$ and $x = (\delta' - \delta) D' \le 9/40$. The square root of the relative
entropy term is at most
$\frac12(\delta' - \delta)\, y\,(1 + \eta/2)(1 + 3\delta'/5)(1 - x/2 + 3x^2/8)$ with $\eta = D'/T$,
so with $p(x) = 1 - x/2 + 3x^2/8$ the expression is at least
$$
\frac{9}{80} y \Big(\frac{2}{2 + x} - 0.468\, p(x) - 0.0252\Big) - \frac{D'}{2},
$$
which is at least $0.0495\, y - D'/2$, while $y \ge 0.3756\sqrt{DSAT}$ and
$D'/2 \le \sqrt{DSAT}/400$.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Section 6.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RegretLowerBound

-- a decimal upper bound for the square root of `3`
private theorem sqrt_three_le : √3 ≤ 17321 / 10000 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- **Arithmetic of the reward case. For reals $S, A \ge 0$, $D \le 49$, $T > 0$ and $N \ge 80$ with
$N \ge \frac45 SA$, and the gap $\varepsilon = \frac14\sqrt{N/T}$:
$0.015\sqrt{DSAT} \le \varepsilon\big(T - (T + T\sqrt{6\varepsilon^2 N T/2})/N\big)$.**
The square root of a negative argument is zero.

Source: derived here. -/
theorem le_rewardNeedleBound {S A D N T : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hD : D ≤ 49)
    (hN : 4 / 5 * (S * A) ≤ N) (hN80 : 80 ≤ N) (hT : 0 < T) :
    3 / 200 * √(D * S * A * T) ≤
      √(N / T) / 4 * (T - (T + T * √(6 * (√(N / T) / 4) ^ 2 * N * T / 2)) / N) := by
  have hN0 : 0 < N := by linarith
  have hr2 : √(N / T) ^ 2 = N / T := Real.sq_sqrt (by positivity)
  have hk : 6 * (√(N / T) / 4) ^ 2 * N * T / 2 = (√3 / 4 * N) ^ 2 := by
    rw [div_pow, hr2, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp
    ring
  have hrT : √(N / T) * T = √(N * T) := by
    rw [← Real.sqrt_sq hT.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
    congr 1
    field_simp
  rw [hk, Real.sqrt_sq (by positivity)]
  have he : √(N / T) / 4 * (T - (T + T * (√3 / 4 * N)) / N) =
      √(N * T) / 4 * (1 - 1 / N - √3 / 4) := by
    rw [← hrT]
    field_simp
    ring
  rw [he]
  have h3 := sqrt_three_le
  have hb : 5544 / 10000 ≤ 1 - 1 / N - √3 / 4 := by
    have : 1 / N ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) hN80
    linarith
  have hsq : 3 / 200 * √(D * S * A * T) ≤ 1386 / 10000 * √(N * T) := by
    by_cases hD0 : D * S * A * T ≤ 0
    · rw [Real.sqrt_eq_zero'.2 hD0, mul_zero]
      positivity
    have hDSA : 0 ≤ D := by
      by_contra h
      have : D * S * A * T ≤ 0 := by
        have h1 : D * (S * A * T) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h)) (by positivity)
        linarith [show D * S * A * T = D * (S * A * T) by ring]
      exact hD0 this
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 200), ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1386 / 10000), ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hSAT : 0 ≤ S * A * T := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hN hT.le, mul_le_mul_of_nonneg_right hD hSAT]
  calc 3 / 200 * √(D * S * A * T) ≤ 1386 / 10000 * √(N * T) := hsq
    _ ≤ √(N * T) / 4 * (1 - 1 / N - √3 / 4) := by
      have : 0 ≤ √(N * T) := Real.sqrt_nonneg _
      nlinarith

-- the factors bounding the square root of the relative entropy term
private theorem one_add_le_factors {x d η : ℝ} (hx0 : 0 ≤ x) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16) :
    1 + η ≤ (1 + η / 2) ^ 2 * ((1 - d) * (1 + 3 * d / 5) ^ 2) *
      ((1 + x) * (1 - x / 2 + 3 * x ^ 2 / 8) ^ 2) := by
  have h1 : 1 + η ≤ (1 + η / 2) ^ 2 := by nlinarith [sq_nonneg η]
  have h2 : 1 ≤ (1 - d) * (1 + 3 * d / 5) ^ 2 := by
    have e : (1 - d) * (1 + 3 * d / 5) ^ 2 = 1 + d * (5 - 21 * d - 9 * d ^ 2) / 25 := by ring
    have : 0 ≤ d * (5 - 21 * d - 9 * d ^ 2) := mul_nonneg hd0 (by nlinarith)
    rw [e]
    linarith
  have h3 : 1 ≤ (1 + x) * (1 - x / 2 + 3 * x ^ 2 / 8) ^ 2 := by
    have e : (1 + x) * (1 - x / 2 + 3 * x ^ 2 / 8) ^ 2 =
        1 + x ^ 3 * (40 - 15 * x + 9 * x ^ 2) / 64 := by ring
    have : 0 ≤ x ^ 3 * (40 - 15 * x + 9 * x ^ 2) := mul_nonneg (pow_nonneg hx0 3) (by nlinarith)
    rw [e]
    linarith
  have h12 : 1 + η ≤ (1 + η / 2) ^ 2 * ((1 - d) * (1 + 3 * d / 5) ^ 2) := by
    calc 1 + η ≤ (1 + η / 2) ^ 2 * 1 := by rw [mul_one]; exact h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc 1 + η ≤ (1 + η / 2) ^ 2 * ((1 - d) * (1 + 3 * d / 5) ^ 2) * 1 := by rw [mul_one]; exact h12
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg _) (zero_le_one.trans h2))

-- the bracket of the transition bound, for `0 ≤ x ≤ 9/40`
private theorem bracket_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 9 / 40) :
    44 / 100 + 201 / 8000 + 9 / 20 * (401 / 400) * (83 / 80) * (1 - x / 2 + 3 * x ^ 2 / 8) ≤
      2 / (2 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0,
    mul_nonneg (mul_nonneg hx0 hx0) (by linarith : (0 : ℝ) ≤ 9 / 40 - x)]

/-- **Arithmetic of the transition case. For reals $S, A \ge 10$, $D \ge 50$, $T \ge DSA$, $N$ with
$\frac{9}{25} SA \le N \le \frac12 SA$ and $N \ge 40$, $D'$ with
$\frac{49}{125} D \le D' \le \frac12 D$, and $\delta = 1/D'$,
$\delta' = \delta + \frac{9}{20}\sqrt{N/(T D')}$ and
$\kappa = (\delta' - \delta)^2/(\delta'(1 - \delta'))$: with $U = (\delta T + 1)/(2\delta)$ and
$W = (U + T\sqrt{\kappa N U/2})/N$, the expression
$T\delta'/(\delta + \delta') - (\delta T + (\delta' - \delta) W + 1)/(2\delta)$ is at least
$0.015\sqrt{DSAT}$.**

Source: derived here. -/
theorem le_transitionNeedleBound {S A D N Dp T δ δ' κ : ℝ} (hS : 10 ≤ S) (hA : 10 ≤ A)
    (hD : 50 ≤ D) (hT : D * S * A ≤ T) (hN : 9 / 25 * (S * A) ≤ N) (hNu : N ≤ S * A / 2)
    (hN40 : 40 ≤ N) (hDp : 49 / 125 * D ≤ Dp) (hDpu : Dp ≤ D / 2) (hδ : δ = 1 / Dp)
    (hδ' : δ' = δ + 9 / 20 * √(N / (T * Dp))) (hκ : κ = (δ' - δ) ^ 2 / (δ' * (1 - δ'))) :
    3 / 200 * √(D * S * A * T) ≤
      T * (δ' / (δ + δ')) - (δ * T + (δ' - δ) * (((δ * T + 1) / (2 * δ) +
        T * √(κ * N * ((δ * T + 1) / (2 * δ)) / 2)) / N) + 1) / (2 * δ) := by
  have hDp0 : 0 < Dp := by linarith
  have hSA : 100 ≤ S * A := by nlinarith
  have hT0 : 0 < T := by nlinarith
  have hN0 : 0 < N := by linarith
  -- the square root `y = √(N T D')` and the parameter `x = ε D'`
  set y := √(N * T * Dp) with hy
  have hy2 : y ^ 2 = N * T * Dp := Real.sq_sqrt (by positivity)
  have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hε : √(N / (T * Dp)) = y / (T * Dp) := by
    rw [hy, show N / (T * Dp) = N * T * Dp / (T * Dp) ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  set x := 9 / 20 * y / T with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 = (9 / 20) ^ 2 * (N * Dp / T) := by
    rw [hx, div_pow, mul_pow, hy2]
    field_simp
  have hNDp : N * Dp ≤ T / 4 := by
    have : N * Dp ≤ (S * A / 2) * (D / 2) := mul_le_mul hNu hDpu hDp0.le (by positivity)
    nlinarith
  have hx1 : x ≤ 9 / 40 := by
    have : x ^ 2 ≤ (9 / 40) ^ 2 := by
      rw [hx2]
      have : N * Dp / T ≤ 1 / 4 := by rw [div_le_iff₀ hT0]; linarith
      nlinarith
    nlinarith
  -- the needle probabilities in terms of `x`
  have hδ'x : δ' = (1 + x) / Dp := by
    rw [hδ', hδ, hε, hx]
    field_simp
  have hεx : δ' - δ = x / Dp := by
    rw [hδ'x, hδ]
    field_simp
    ring
  have hδ'1 : δ' ≤ 1 / 16 := by
    rw [hδ'x, div_le_iff₀ hDp0]
    linarith
  have hδ'0 : 0 < δ' := by rw [hδ'x]; positivity
  have hxT : x * T = 9 / 20 * y := by rw [hx]; field_simp
  clear_value x y
  -- the ratio `η = D' / T`
  set η := Dp / T with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 200 := by
    rw [hη, div_le_iff₀ hT0]
    nlinarith
  -- the square root of the relative entropy term
  set U := (δ * T + 1) / (2 * δ) with hU
  have hUe : U = (T + Dp) / 2 := by
    rw [hU, hδ]
    field_simp
  set p := 1 - x / 2 + 3 * x ^ 2 / 8 with hp
  have hp0 : 0 < p := by nlinarith
  set g := (1 + η / 2) * (1 + 3 * δ' / 5) * p with hg
  have hg0 : 0 ≤ g := by positivity
  have hs : √(κ * N * U / 2) ≤ (δ' - δ) * y / 2 * g := by
    rw [← Real.sqrt_sq (show 0 ≤ (δ' - δ) * y / 2 * g by rw [hεx]; positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h123 := one_add_le_factors hx0 hδ'0.le hδ'1 (η := η) (x := x)
    have hd : 0 < δ' * (1 - δ') := by
      have : 0 < 1 - δ' := by linarith
      positivity
    have hTDp : Dp * δ' = 1 + x := by rw [hδ'x]; field_simp
    have hTη : T + Dp = T * (1 + η) := by rw [hη]; field_simp
    have hL : κ * N * U / 2 = x ^ 2 * N / (4 * Dp ^ 2) * ((T + Dp) / (δ' * (1 - δ'))) := by
      rw [hκ, hUe, hεx]
      field_simp
      ring
    have hR : ((δ' - δ) * y / 2 * g) ^ 2 = x ^ 2 * N / (4 * Dp ^ 2) * (T * Dp * g ^ 2) := by
      rw [hεx]
      have e : (x / Dp * y / 2 * g) ^ 2 = x ^ 2 * y ^ 2 / (4 * Dp ^ 2) * g ^ 2 := by ring
      rw [e, hy2]
      ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hd, hTη]
    have e : T * Dp * g ^ 2 * (δ' * (1 - δ')) = T * ((1 + η / 2) ^ 2 *
        ((1 - δ') * (1 + 3 * δ' / 5) ^ 2) * ((Dp * δ') * p ^ 2)) := by
      rw [hg]
      ring
    rw [e, hTDp]
    exact mul_le_mul_of_nonneg_left h123 hT0.le
  -- the right side in terms of `x`
  set s := √(κ * N * U / 2) with hsdef
  have hRHS : T * (δ' / (δ + δ')) - (δ * T + (δ' - δ) * ((U + T * s) / N) + 1) / (2 * δ) =
      9 / 20 * y / (2 * (2 + x)) - 9 / 20 * y * (1 + η) / (4 * N) - x * T * s / (2 * N) -
        Dp / 2 := by
    have hUη : U = T * (1 + η) / 2 := by
      rw [hUe, hη]
      field_simp
    rw [hδ'x, hδ, hUη, ← hxT]
    field_simp
    ring
  rw [hRHS]
  clear_value s U g
  clear hRHS hδ hδ' hκ hε
  -- bounds for the three terms
  have hs' : x * T * s / (2 * N) ≤ 81 / 400 * y * g / 4 := by
    have h1 : x * T * s / (2 * N) ≤ x * T * ((δ' - δ) * y / 2 * g) / (2 * N) := by
      gcongr
    have h2 : x * T * ((δ' - δ) * y / 2 * g) / (2 * N) = x ^ 2 * T * y * g / (4 * N * Dp) := by
      rw [hεx]
      field_simp
      ring
    have h3 : x ^ 2 * T * y * g / (4 * N * Dp) = 81 / 400 * y * g / 4 := by
      rw [hx2]
      field_simp
      ring
    linarith
  have hg' : g ≤ 401 / 400 * (83 / 80) * p := by
    rw [hg]
    have : 1 + η / 2 ≤ 401 / 400 := by linarith
    have : 1 + 3 * δ' / 5 ≤ 83 / 80 := by linarith
    gcongr
  have hNη : (1 + η) / (4 * N) ≤ 201 / 200 / 160 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc (1 + η) * 160 ≤ 201 / 200 * 160 := by gcongr; linarith
      _ ≤ 201 / 200 * (4 * N) := by gcongr; linarith
  have hbr : 44 / 100 + 201 / 8000 + 9 / 20 * (401 / 400) * (83 / 80) * p ≤ 2 / (2 + x) := by
    rw [hp]
    exact bracket_le hx0 hx1
  clear_value p η
  have hbound : 99 / 2000 * y - Dp / 2 ≤
      9 / 20 * y / (2 * (2 + x)) - 9 / 20 * y * (1 + η) / (4 * N) - x * T * s / (2 * N) -
        Dp / 2 := by
    have e1 : 9 / 20 * y / (2 * (2 + x)) = 9 / 20 * (y / 4) * (2 / (2 + x)) := by
      field_simp
      ring
    have e2 : 9 / 20 * y * (1 + η) / (4 * N) = 9 / 20 * y * ((1 + η) / (4 * N)) := by ring
    rw [e1, e2]
    have hp1 : 81 / 400 * y * g / 4 ≤ 81 / 400 * y * (401 / 400 * (83 / 80) * p) / 4 := by
      gcongr
    linarith [mul_le_mul_of_nonneg_left hNη (show 0 ≤ 9 / 20 * y by positivity),
      mul_le_mul_of_nonneg_left hbr (show 0 ≤ 9 / 20 * (y / 4) by positivity)]
  -- the target in terms of `y`
  have hz2 : √(D * S * A * T) ^ 2 = D * S * A * T := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ √(D * S * A * T) := Real.sqrt_nonneg _
  generalize √(D * S * A * T) = z at hz2 hz0 ⊢
  have hDSA : 0 ≤ D * S * A := by
    have : (0 : ℝ) ≤ D := by linarith only [hD]
    have : (0 : ℝ) ≤ S := by linarith only [hS]
    have : (0 : ℝ) ≤ A := by linarith only [hA]
    positivity
  have hX : 0 ≤ D * S * A * T := mul_nonneg hDSA hT0.le
  have hyz : 3756 / 10000 * z ≤ y := by
    have : (3756 / 10000 * z) ^ 2 ≤ y ^ 2 := by
      rw [mul_pow, hz2, hy2]
      have h1 : 9 / 25 * (S * A) * T * (49 / 125 * D) ≤ N * T * Dp :=
        mul_le_mul (mul_le_mul_of_nonneg_right hN hT0.le) hDp (by positivity) (by positivity)
      linarith only [h1, hX]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) hz0) hy0.le two_ne_zero).1 this
  have hzD : D * S * A ≤ z := by
    have : (D * S * A) ^ 2 ≤ z ^ 2 := by
      rw [hz2, sq]
      exact mul_le_mul_of_nonneg_left hT hDSA
    exact (pow_le_pow_iff_left₀ hDSA hz0 two_ne_zero).1 this
  have hDpz : Dp / 2 ≤ z / 400 := by
    have : D * 100 ≤ D * S * A := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSA (by linarith only [hD])
    linarith only [this, hzD, hDpu]
  linarith only [hbound, hyz, hDpz, hz0]

/-! ### The parameters of the constructions -/

/-- **Number of shift actions. For a natural number $A \ge 10$ there is a natural number $B$ with
$2 \le B$, $5B \le A$ and $A \le B^4$.**

Source: derived here. -/
theorem exists_shiftCount {A : ℕ} (hA : 10 ≤ A) : ∃ B, 2 ≤ B ∧ 5 * B ≤ A ∧ A ≤ B ^ 4 := by
  classical
  have hex : ∃ b, A ≤ b ^ 4 := ⟨A, by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    have h1 : Nat.find hex ≤ 1 := by omega
    have := Nat.find_spec hex
    have : Nat.find hex ^ 4 ≤ 1 := by
      calc Nat.find hex ^ 4 ≤ 1 ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 1 := by norm_num
    omega
  · set B := Nat.find hex with hB
    have hmin : ¬ A ≤ (B - 1) ^ 4 := Nat.find_min hex (by
      have : 1 ≤ B := by
        by_contra h0
        have h0 : B = 0 := by omega
        have := Nat.find_spec hex
        rw [← hB, h0] at this
        simp at this
        omega
      omega)
    by_cases h2 : B ≤ 2
    · omega
    · have h3 : 3 ≤ B := by omega
      obtain ⟨c, hc⟩ : ∃ c, B = c + 3 := ⟨B - 3, by omega⟩
      rw [hc] at hmin ⊢
      have : (c + 3 - 1) ^ 4 = (c + 2) ^ 4 := by congr 1
      rw [this] at hmin
      have e : (c + 2) ^ 4 = c ^ 4 + 8 * c ^ 3 + 24 * c ^ 2 + 32 * c + 16 := by ring
      have : 5 * (c + 3) ≤ (c + 2) ^ 4 := by
        rw [e]
        linarith [Nat.zero_le (c ^ 4), Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 2)]
      omega

/-- **Depth of the routing graph. For natural numbers $S$, $A$, $B \ge 1$ and $D$ with
$S^{20} \le A^D$ and $A \le B^4$: $S \le B^L$ for $L = \lceil D/5 \rceil$.**

Source: derived here. -/
theorem le_pow_of_pow_twenty_le {S A B D : ℕ} (hB : 1 ≤ B) (h : S ^ 20 ≤ A ^ D)
    (hAB : A ≤ B ^ 4) : S ≤ B ^ ((D + 4) / 5) := by
  have h1 : (S ^ 5) ^ 4 ≤ (B ^ D) ^ 4 := by
    calc (S ^ 5) ^ 4 = S ^ 20 := by ring
      _ ≤ A ^ D := h
      _ ≤ (B ^ 4) ^ D := Nat.pow_le_pow_left hAB D
      _ = (B ^ D) ^ 4 := by ring
  have h2 : S ^ 5 ≤ B ^ D := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have h3 : B ^ D ≤ (B ^ ((D + 4) / 5)) ^ 5 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hB (by omega)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (h2.trans h3)

end Cslib.Algorithms.Lean.MarkovDecision.RegretLowerBound
