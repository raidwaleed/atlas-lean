/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The arithmetic of the regret bound of UCRL2

Three arithmetic statements for the UCRL2 regret bound with real parameters $S\ge1$, $A\ge1$,
$D\ge1$, $0<\delta<1$ and a natural number $T$ of steps.

* `lt_regretBound_of_lt`: for $1 < T < SA$ and $S \ge 1$, $T < \sqrt{SAT}$ and $\sqrt{SAT}$ is
  below $34 DS\sqrt{AT\log(T/\delta)}$.
* `sum_le_regretBound`: for $S \ge 2$, $T \ge 2$ and $SA \le T$, the deviation levels
  $\sqrt{2T\log(4T^2/\delta)}$ and $D\sqrt{2T\log(4T^2/\delta)}$, the episode term
  $DSA\log_2(8T/(SA))$ and the bound of `UCRL2WidthSum` on the confidence widths sum to at most
  $34 DS\sqrt{AT\log(T/\delta)}$.
* `div_le_of_le_regretBound`: a sequence $\Delta$ with $\Delta_T \le T$ for every $T$ and below
  the regret bound for every $T > 1$ has $\Delta_T/T \le \varepsilon$ for every $\varepsilon > 0$
  and every $T \ge 4 \cdot 34^2 D^2S^2A/\varepsilon^2 \cdot \log(34DSA/(\delta\varepsilon))$.

## Proof

For $S\ge2$ and $SA\le T$, put $L=\log(T/\delta)>0.69$. Then
$\log(4T^2/\delta)\le4L$, $\log(2AT/\delta)\le2L$,
$\log(2SAT/\delta) \le 3L$ and $\log_2(8x) \le 3\sqrt{x}$ for $x \ge 1$; the six terms are then
at most $\sqrt 2$, $\sqrt 2$, $3$, $12.8$, $11.1$ and $2.1$ times $DS\sqrt{ATL}$, and these
factors sum to less than $34$. For the threshold, with $y = 34DSA/(\delta\varepsilon)$ and
$c = 34^2D^2S^2A/\varepsilon^2 = y^2\delta^2/A$: for $\varepsilon < 1$, $y > 4$ and
$c\log(T/\delta) \le T$ for every $T \ge 4c\log y$.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Section 4 and Corollary 3.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UCRL2

/-! ### Elementary bounds -/

-- a square root is at most `c X` when its argument is at most `c ^ 2 X ^ 2`
private theorem sqrt_le_mul_of_le {a c X : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (h : a ≤ c ^ 2 * X ^ 2) :
    √a ≤ c * X := by
  calc √a ≤ √((c * X) ^ 2) := Real.sqrt_le_sqrt (by rw [mul_pow]; exact h)
    _ = c * X := Real.sqrt_sq (mul_nonneg hc hX)

-- a numerical bound on the square root of `2`
private theorem sqrt_two_lt : √2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

-- the logarithm of `T / δ` is more than `0.69` for `T ≥ 2` and `0 < δ < 1`
private theorem log_div_gt {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 2 ≤ T) :
    0.69 < Real.log (T / δ) := by
  have h2 : (2 : ℝ) < T / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have := Real.log_lt_log (by norm_num) h2
  linarith [Real.log_two_gt_d9]

-- `log (x / δ) ≤ k log (T / δ)` when `0 < x ≤ T ^ k`, `k ≥ 1` and `0 < δ ≤ 1`
private theorem log_div_le_mul {x T δ : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 < x) (hxT : x ≤ T ^ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : Real.log (x / δ) ≤ k * Real.log (T / δ) := by
  have hT : 0 < T ^ k := hx.trans_le hxT
  have h : x / δ ≤ (T / δ) ^ k := by
    rw [div_pow]
    calc x / δ ≤ T ^ k / δ := div_le_div_of_nonneg_right hxT hδ0.le
      _ ≤ T ^ k / δ ^ k :=
          div_le_div_of_nonneg_left hT.le (pow_pos hδ0 k) (pow_le_of_le_one hδ0.le hδ1 hk)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

-- `log₂ (8 x) ≤ 3 √x` for `x ≥ 1`
private theorem logb_eight_mul_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 (8 * x) ≤ 3 * √x := by
  have hy : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have hlog2 := Real.log_two_gt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hsq : Real.log x = 2 * Real.log √x := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have hly : Real.log √x ≤ √x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [Real.logb, div_le_iff₀ hl2, Real.log_mul (by norm_num) (by linarith), h8, hsq]
  nlinarith

/-! ### The pieces of the regret bound -/

-- the deviation terms: `√(2 T l) ≤ √2 S K` for `l ≤ 4 L` and `S² A ≥ 4`, with `K² = A T L`
private theorem deviation_le {S A T L K l : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hl : l ≤ 4 * L)
    (hS : 0 ≤ S) (hK : 0 ≤ K) (hKsq : K ^ 2 = A * T * L) (h4 : 4 ≤ S ^ 2 * A) :
    √(2 * T * l) ≤ √2 * (S * K) := by
  refine sqrt_le_mul_of_le (Real.sqrt_nonneg 2) (mul_nonneg hS hK) ?_
  rw [Real.sq_sqrt (by norm_num), mul_pow, hKsq]
  have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * T)
  have h2 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hT hL)
  nlinarith

-- the episode term: `S A log₂ (8T/(SA)) ≤ 3 S K` for `SA ≤ T` and `S L ≥ 1`
private theorem episodes_le {S A T L K : ℝ} (hS : 0 < S) (hA : 0 < A) (hSA : S * A ≤ T)
    (hSL : 1 ≤ S * L) (hKdef : K = √(A * T * L)) :
    S * A * Real.logb 2 (8 * T / (S * A)) ≤ 3 * (S * K) := by
  have hSA0 : 0 < S * A := mul_pos hS hA
  have hT0 : 0 < T := lt_of_lt_of_le hSA0 hSA
  have hx : 1 ≤ T / (S * A) := by
    rw [le_div_iff₀ hSA0]
    linarith
  have hlb := logb_eight_mul_le hx
  rw [← mul_div_assoc] at hlb
  have hAx : A * √(T / (S * A)) ≤ K := by
    rw [hKdef]
    calc A * √(T / (S * A)) = √(A ^ 2 * (T / (S * A))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA.le]
      _ ≤ √(A * T * L) := by
          refine Real.sqrt_le_sqrt ?_
          rw [show A ^ 2 * (T / (S * A)) = A * T * (1 / S) by field_simp]
          have : 1 / S ≤ L := by
            rw [div_le_iff₀ hS]
            linarith
          exact mul_le_mul_of_nonneg_left this (mul_nonneg hA.le hT0.le)
  calc S * A * Real.logb 2 (8 * T / (S * A)) ≤ S * A * (3 * √(T / (S * A))) :=
        mul_le_mul_of_nonneg_left hlb hSA0.le
    _ = 3 * (S * (A * √(T / (S * A)))) := by ring
    _ ≤ 3 * (S * K) := by
        have := mul_le_mul_of_nonneg_left hAx hS.le
        linarith

-- the transition radii: `D √(14 S l) (√2 + 1) √(SAT) ≤ 12.8 D S K` for `0 ≤ l ≤ 2 L`
private theorem transitionWidth_le {S A T L K D l : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (hl0 : 0 ≤ l) (hl : l ≤ 2 * L) (hK : 0 ≤ K) (hKsq : K ^ 2 = A * T * L) :
    D * √(14 * S * l) * ((√2 + 1) * √(S * A * T)) ≤ 12.8 * (D * S * K) := by
  have h28 : √28 < 5.2916 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2 := sqrt_two_lt
  have hkey : √(14 * S * l * (S * A * T)) ≤ √28 * (S * K) := by
    refine sqrt_le_mul_of_le (Real.sqrt_nonneg _) (mul_nonneg hS hK) ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow, hKsq]
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 14 * S * (S * A * T))
    nlinarith
  have hprod : √(14 * S * l) * √(S * A * T) = √(14 * S * l * (S * A * T)) :=
    (Real.sqrt_mul (by positivity) _).symm
  have hc : (√2 + 1) * √28 ≤ 12.8 := by nlinarith [Real.sqrt_nonneg 28, Real.sqrt_nonneg 2]
  calc D * √(14 * S * l) * ((√2 + 1) * √(S * A * T))
      = D * (√2 + 1) * √(14 * S * l * (S * A * T)) := by rw [← hprod]; ring
    _ ≤ D * (√2 + 1) * (√28 * (S * K)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = ((√2 + 1) * √28) * (D * S * K) := by ring
    _ ≤ 12.8 * (D * S * K) := mul_le_mul_of_nonneg_right hc (by positivity)

-- the reward radii: `2 √(7/2 l) (√2 + 1) √(SAT) ≤ 11.1 D S K` for `0 ≤ l ≤ 3 L`, `D² S ≥ 2`
private theorem rewardWidth_le {S A T L K D l : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hl0 : 0 ≤ l) (hl : l ≤ 3 * L) (hK : 0 ≤ K)
    (hKsq : K ^ 2 = A * T * L) (hDS : 2 ≤ D ^ 2 * S) :
    2 * √(7 / 2 * l) * ((√2 + 1) * √(S * A * T)) ≤ 11.1 * (D * S * K) := by
  have h525 : √5.25 < 2.292 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2 := sqrt_two_lt
  have hkey : √(7 / 2 * l * (S * A * T)) ≤ √5.25 * (D * S * K) := by
    refine sqrt_le_mul_of_le (Real.sqrt_nonneg _) (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow, mul_pow, hKsq]
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 7 / 2 * (S * A * T))
    have h2 := mul_le_mul_of_nonneg_right hDS (by positivity : (0 : ℝ) ≤ S * A * T * L)
    nlinarith
  have hprod : √(7 / 2 * l) * √(S * A * T) = √(7 / 2 * l * (S * A * T)) :=
    (Real.sqrt_mul (by positivity) _).symm
  have hc : 2 * (√2 + 1) * √5.25 ≤ 11.1 := by
    nlinarith [Real.sqrt_nonneg 5.25, Real.sqrt_nonneg 2]
  calc 2 * √(7 / 2 * l) * ((√2 + 1) * √(S * A * T))
      = 2 * (√2 + 1) * √(7 / 2 * l * (S * A * T)) := by rw [← hprod]; ring
    _ ≤ 2 * (√2 + 1) * (√5.25 * (D * S * K)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (2 * (√2 + 1) * √5.25) * (D * S * K) := by ring
    _ ≤ 11.1 * (D * S * K) := mul_le_mul_of_nonneg_right hc (by positivity)

-- the planning accuracy: `(√2 + 1) √(SAT) ≤ 2.1 D S K` for `D² S L ≥ 1.38`
private theorem accuracyWidth_le {S A T L K D : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hKsq : K ^ 2 = A * T * L) (hDSL : 1.38 ≤ D ^ 2 * S * L) :
    1 * ((√2 + 1) * √(S * A * T)) ≤ 2.1 * (D * S * K) := by
  have hs2 := sqrt_two_lt
  have hkey : √(S * A * T) ≤ 0.86 * (D * S * K) := by
    refine sqrt_le_mul_of_le (by norm_num) (by positivity) ?_
    simp only [mul_pow]
    rw [hKsq]
    have hSAT : 0 ≤ S * A * T := by positivity
    have := mul_le_mul_of_nonneg_left hDSL hSAT
    nlinarith
  have hc : (√2 + 1) * 0.86 ≤ 2.1 := by nlinarith
  calc 1 * ((√2 + 1) * √(S * A * T)) = (√2 + 1) * √(S * A * T) := one_mul _
    _ ≤ (√2 + 1) * (0.86 * (D * S * K)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = ((√2 + 1) * 0.86) * (D * S * K) := by ring
    _ ≤ 2.1 * (D * S * K) := mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### The three statements -/

/-- **Fewer steps than pairs. For real numbers $S \ge 1$, $A \ge 1$, $D \ge 1$, $0 < \delta < 1$ and
a number $T$ of steps with $1 < T < SA$: $T < \sqrt{SAT}$ and
$\sqrt{SAT} < 34 DS\sqrt{AT\log(T/\delta)}$.**

Source: derived here. -/
theorem lt_regretBound_of_lt {S A D δ : ℝ} {T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 1 < T) (hTSA : (T : ℝ) < S * A) :
    (T : ℝ) < √(S * A * T) ∧ √(S * A * T) < 34 * D * S * √(A * T * Real.log (T / δ)) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hL := log_div_gt hδ0 hδ1 hT2
  have hT0 : (0 : ℝ) < T := by linarith
  constructor
  · rw [Real.lt_sqrt (by positivity)]
    nlinarith
  · have hK : 0 ≤ √(A * T * Real.log (T / δ)) := Real.sqrt_nonneg _
    have hKsq : √(A * T * Real.log (T / δ)) ^ 2 = A * T * Real.log (T / δ) :=
      Real.sq_sqrt (by positivity)
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, hKsq]
    have hP : 0 < S ^ 2 * A * T := by positivity
    have hS2 : S * A * T ≤ S ^ 2 * A * T := by
      have : S ≤ S ^ 2 := by nlinarith
      have hAT : 0 ≤ A * T := by positivity
      nlinarith
    have e : (34 * D * S) ^ 2 * (A * T * Real.log (T / δ)) =
        (1156 * D ^ 2 * Real.log (T / δ)) * (S ^ 2 * A * T) := by ring
    have h1 : 1 < 1156 * D ^ 2 * Real.log (T / δ) := by nlinarith
    rw [e]
    nlinarith

/-- **The constant 34. For real numbers $S \ge 2$, $A \ge 1$, $D \ge 1$, $0 < \delta < 1$ and a
number $T \ge 2$ of steps with $SA \le T$, let $e = \sqrt{2T\log(4T^2/\delta)}$ and
$c = D\sqrt{14S\log(2AT/\delta)} + 2\sqrt{(7/2)\log(2SAT/\delta)} + 1$: then
$e + De + DSA\log_2(8T/(SA)) + c(\sqrt 2 + 1)\sqrt{SAT} \le 34 DS\sqrt{AT\log(T/\delta)}$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 4, in substance; derived here
with the deviation level $e$ and one term $1/\sqrt{t_k}$ per step. -/
theorem sum_le_regretBound {S A D δ : ℝ} {T : ℕ} (hS : 2 ≤ S) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 2 ≤ T) (hSA : S * A ≤ T) :
    √(2 * T * Real.log (4 * T ^ 2 / δ)) + D * √(2 * T * Real.log (4 * T ^ 2 / δ)) +
        D * (S * A * Real.logb 2 (8 * T / (S * A))) +
        (D * √(14 * S * Real.log (2 * A * T / δ)) +
            2 * √(7 / 2 * Real.log (2 * S * A * T / δ)) + 1) *
          ((√2 + 1) * √(S * A * T)) ≤
      34 * D * S * √(A * T * Real.log (T / δ)) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hS0 : 0 < S := by linarith
  have hA0 : 0 < A := by linarith
  have hD0 : 0 ≤ D := by linarith
  set L := Real.log (T / δ) with hLdef
  have hL : 0.69 < L := log_div_gt hδ0 hδ1 hT2
  set K := √(A * T * L) with hKdef
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = A * T * L := Real.sq_sqrt (by positivity)
  have hX : 0 ≤ D * S * K := by positivity
  -- the logarithms
  have hl4 : Real.log (4 * T ^ 2 / δ) ≤ 4 * L := by
    have hT4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
    have h : 4 * (T : ℝ) ^ 2 ≤ T ^ 4 := by
      calc 4 * (T : ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right hT4 (sq_nonneg _)
        _ = T ^ 4 := by ring
    have := log_div_le_mul (by norm_num) (by positivity) h hδ0 hδ1.le
    exact_mod_cast this
  have hl2 : Real.log (2 * A * T / δ) ≤ 2 * L := by
    have h2A : 2 * A ≤ T := by nlinarith
    have h : 2 * A * T ≤ (T : ℝ) ^ 2 := by
      calc 2 * A * T ≤ T * T := mul_le_mul_of_nonneg_right h2A hT0.le
        _ = T ^ 2 := by ring
    have := log_div_le_mul (by norm_num) (by positivity) h hδ0 hδ1.le
    exact_mod_cast this
  have hl3 : Real.log (2 * S * A * T / δ) ≤ 3 * L := by
    have h2SA : 2 * (S * A) ≤ T * T := mul_le_mul hT2 hSA (by positivity) (by positivity)
    have h : 2 * S * A * T ≤ (T : ℝ) ^ 3 := by
      calc 2 * S * A * T = 2 * (S * A) * T := by ring
        _ ≤ T * T * T := mul_le_mul_of_nonneg_right h2SA hT0.le
        _ = T ^ 3 := by ring
    have := log_div_le_mul (by norm_num) (by positivity) h hδ0 hδ1.le
    exact_mod_cast this
  have hl2' : 0 ≤ Real.log (2 * A * T / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]
    nlinarith)
  have hl3' : 0 ≤ Real.log (2 * S * A * T / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]
    have h1 : (1 : ℝ) ≤ S * A := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * S * A * T := by
      have := mul_le_mul h1 hT2 (by norm_num) (by positivity)
      nlinarith
    nlinarith)
  -- the constants
  have hSS : 4 ≤ S ^ 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ S * S := mul_le_mul hS hS (by norm_num) hS0.le
      _ = S ^ 2 := by ring
  have h4 : 4 ≤ S ^ 2 * A := by
    calc (4 : ℝ) = 4 * 1 := by norm_num
      _ ≤ S ^ 2 * A := mul_le_mul hSS hA (by norm_num) (by positivity)
  have hD1 : 1 ≤ D ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ D * D := mul_le_mul hD hD (by norm_num) hD0
      _ = D ^ 2 := by ring
  have hDS : 2 ≤ D ^ 2 * S := by
    calc (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ D ^ 2 * S := mul_le_mul hD1 hS (by norm_num) (by positivity)
  have hDSL : 1.38 ≤ D ^ 2 * S * L := by
    calc (1.38 : ℝ) = 2 * 0.69 := by norm_num
      _ ≤ D ^ 2 * S * L := mul_le_mul hDS hL.le (by norm_num) (by positivity)
  have hSL : 1 ≤ S * L := by
    calc (1 : ℝ) ≤ 2 * 0.69 := by norm_num
      _ ≤ S * L := mul_le_mul hS hL.le (by norm_num) hS0.le
  -- the pieces
  have hdev := deviation_le hT0.le (by linarith) hl4 hS0.le hK0 hKsq h4
  have hSK : S * K ≤ D * S * K := by
    have := le_mul_of_one_le_left (mul_nonneg hS0.le hK0) hD
    linarith [mul_assoc D S K]
  have hp1 : √(2 * T * Real.log (4 * T ^ 2 / δ)) ≤ √2 * (D * S * K) :=
    hdev.trans (mul_le_mul_of_nonneg_left hSK (Real.sqrt_nonneg 2))
  have hp2 : D * √(2 * T * Real.log (4 * T ^ 2 / δ)) ≤ √2 * (D * S * K) :=
    (mul_le_mul_of_nonneg_left hdev hD0).trans_eq (by ring)
  have hp3 : D * (S * A * Real.logb 2 (8 * T / (S * A))) ≤ 3 * (D * S * K) :=
    (mul_le_mul_of_nonneg_left (episodes_le hS0 hA0 hSA hSL hKdef) hD0).trans_eq (by ring)
  have hp4 := transitionWidth_le hS0.le hA0.le hT0.le hD0 hl2' hl2 hK0 hKsq
  have hp5 := rewardWidth_le hS0.le hA0.le hT0.le (by linarith) hD0 hl3' hl3 hK0 hKsq hDS
  have hp6 := accuracyWidth_le hS0.le hA0.le hT0.le hD0 hK0 hKsq hDSL
  have hs2 : √2 * (D * S * K) ≤ 1.4143 * (D * S * K) :=
    mul_le_mul_of_nonneg_right sqrt_two_lt.le hX
  have hsum : (D * √(14 * S * Real.log (2 * A * T / δ)) +
      2 * √(7 / 2 * Real.log (2 * S * A * T / δ)) + 1) * ((√2 + 1) * √(S * A * T)) =
      D * √(14 * S * Real.log (2 * A * T / δ)) * ((√2 + 1) * √(S * A * T)) +
        2 * √(7 / 2 * Real.log (2 * S * A * T / δ)) * ((√2 + 1) * √(S * A * T)) +
        1 * ((√2 + 1) * √(S * A * T)) := by ring
  rw [hsum, show 34 * D * S * K = 34 * (D * S * K) by ring]
  linarith

-- the logarithm of a number at least `4` exceeds `1`
private theorem one_lt_log_of_four_le {y : ℝ} (hy : 4 ≤ y) : 1 < Real.log y := by
  have := Real.log_le_log (by norm_num) hy
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

-- the threshold argument: `c log (T / δ) ≤ T` for `T ≥ 4 c log y`, `c = y² δ² / A`, `y ≥ 4`
private theorem mul_log_le {c y δ A T : ℝ} (hy : 4 ≤ y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A)
    (hcy : c = y ^ 2 * δ ^ 2 / A) (hT : 4 * c * Real.log y ≤ T) : c * Real.log (T / δ) ≤ T := by
  have hy0 : 0 < y := by linarith
  have hA0 : 0 < A := by linarith
  have hc0 : 0 < c := by rw [hcy]; positivity
  have hlog : 1 < Real.log y := one_lt_log_of_four_le hy
  set T₀ := 4 * c * Real.log y with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  have hT0 : 0 < T := hT₀0.trans_le hT
  have hcT₀ : c ≤ T₀ := by
    rw [hT₀]
    nlinarith
  have hstep : c * Real.log (T₀ / δ) ≤ T₀ := by
    have hle : T₀ / δ ≤ y ^ 4 := by
      rw [div_le_iff₀ hδ0, hT₀, hcy]
      have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
      have hAinv : y ^ 2 * δ ^ 2 / A ≤ y ^ 2 * δ ^ 2 := div_le_self (by positivity) hA
      have hlog0 : 0 ≤ Real.log y := by linarith
      have h1 : 4 * (y ^ 2 * δ ^ 2 / A) * Real.log y ≤ 4 * (y ^ 2 * δ ^ 2) * y := by
        have := mul_le_mul hAinv hly hlog0 (by positivity)
        nlinarith
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have h2 : 4 * (y ^ 2 * δ ^ 2) * y ≤ y ^ 4 * δ := by
        have h3 : 0 ≤ y ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 4 * y ^ 3)
        nlinarith [mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ y ^ 3 * δ)]
      linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this
    push_cast at this
    rw [hT₀]
    nlinarith
  have hTT₀ : T₀ ≤ T := hT
  have hsplit : Real.log (T / δ) = Real.log (T₀ / δ) + Real.log (T / T₀) := by
    rw [← Real.log_mul (div_pos hT₀0 hδ0).ne' (div_pos hT0 hT₀0).ne']
    congr 1
    field_simp
  have hlt : Real.log (T / T₀) ≤ T / T₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hT0 hT₀0)
  have h2 : c * (T / T₀ - 1) ≤ T - T₀ := by
    rw [show T / T₀ - 1 = (T - T₀) / T₀ by field_simp]
    rw [mul_div_assoc', div_le_iff₀ hT₀0]
    nlinarith
  rw [hsplit]
  nlinarith

/-- **Corollary 3 for a sequence. For real numbers $S \ge 1$, $A \ge 1$, $D \ge 1$,
$0 < \delta < 1$, $\varepsilon > 0$ and a real sequence $\Delta$ with $\Delta_T \le T$ for every $T$
and $\Delta_T \le 34 DS\sqrt{AT\log(T/\delta)}$ for every $T > 1$: $\Delta_T/T \le \varepsilon$ for
every natural $T \ge 4 \cdot 34^2 D^2S^2A/\varepsilon^2 \cdot \log(34DSA/(\delta\varepsilon))$.**
If the threshold permits $T=0$, the quotient $\Delta_0/0$ is $0$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Corollary 3, in substance; derived here
for every $\varepsilon > 0$. -/
theorem div_le_of_le_regretBound {S A D δ : ℝ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {Δ : ℕ → ℝ} (hΔT : ∀ T, Δ T ≤ T)
    (hΔ : ∀ T : ℕ, 1 < T → Δ T ≤ 34 * D * S * √(A * T * Real.log (T / δ))) {ε : ℝ}
    (hε : 0 < ε) {T : ℕ}
    (hTε : 4 * 34 ^ 2 * D ^ 2 * S ^ 2 * A / ε ^ 2 * Real.log (34 * D * S * A / (δ * ε)) ≤ T) :
    Δ T / T ≤ ε := by
  rcases Nat.eq_zero_or_pos T with rfl | hT1
  · simp [hε.le]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  rw [div_le_iff₀ hT0]
  rcases le_or_gt 1 ε with hε1 | hε1
  · nlinarith [hΔT T]
  -- the case `ε < 1`
  set y := 34 * D * S * A / (δ * ε) with hy
  set c := 34 ^ 2 * D ^ 2 * S ^ 2 * A / ε ^ 2 with hc
  have hDSA : 1 ≤ D * S * A := by
    have := mul_le_mul hD hS (by norm_num) (by linarith)
    nlinarith
  have hy4 : 4 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    have : δ * ε ≤ 1 := by nlinarith
    nlinarith
  have hcy : c = y ^ 2 * δ ^ 2 / A := by
    rw [hc, hy]
    field_simp
  have hT4 : 4 * c * Real.log y ≤ T := by
    calc 4 * c * Real.log y =
        4 * 34 ^ 2 * D ^ 2 * S ^ 2 * A / ε ^ 2 * Real.log (34 * D * S * A / (δ * ε)) := by
          rw [hc, hy]; ring
      _ ≤ T := hTε
  have hcT := mul_log_le hy4 hδ0 hδ1.le hA hcy hT4
  -- `T > 1`
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    have : ε ^ 2 ≤ 1 := by nlinarith
    have hDS1 : 1 ≤ D * S := by nlinarith
    have h1 : 1 ≤ (D * S) ^ 2 * A := by
      have : 1 ≤ (D * S) ^ 2 := by nlinarith
      nlinarith
    rw [show 34 ^ 2 * D ^ 2 * S ^ 2 * A = 34 ^ 2 * ((D * S) ^ 2 * A) by ring]
    nlinarith
  have hlogy : 1 < Real.log y := one_lt_log_of_four_le hy4
  have hT1' : 1 < T := by
    have : (1 : ℝ) < T := by nlinarith
    exact_mod_cast this
  refine (hΔ T hT1').trans ?_
  have hLT : 0 ≤ Real.log (T / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]
    have : (1 : ℝ) < T := by exact_mod_cast hT1'
    nlinarith)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hceq : 34 ^ 2 * D ^ 2 * S ^ 2 * A = ε ^ 2 * c := by
    rw [hc]
    field_simp
  have := mul_le_mul_of_nonneg_left hcT (by positivity : (0 : ℝ) ≤ ε ^ 2 * T)
  calc (34 * D * S) ^ 2 * (A * T * Real.log (T / δ))
      = (34 ^ 2 * D ^ 2 * S ^ 2 * A) * T * Real.log (T / δ) := by ring
    _ = ε ^ 2 * T * (c * Real.log (T / δ)) := by rw [hceq]; ring
    _ ≤ ε ^ 2 * T * T := this
    _ = (ε * T) ^ 2 := by ring

end Cslib.Algorithms.Lean.MarkovDecision.UCRL2
