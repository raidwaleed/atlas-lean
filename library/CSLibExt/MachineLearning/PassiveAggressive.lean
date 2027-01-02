/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Perceptron
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The passive–aggressive algorithm

In a real inner product space `E`, the passive–aggressive algorithm receives labelled examples
`(x_t, y_t)`, with `x_t : E` and a Boolean label of sign `s_t = ±1` (`Perceptron.sign`), and suffers
the hinge loss `ℓ_t(w) = max(0, 1 - s_t ⟪w, x_t⟫)`. It starts from `w_0 = 0` and sets
`w_{t+1} = w_t + τ_t s_t x_t` with the step `τ_t = ℓ_t(w_t) / ‖x_t‖²`. For a nonzero input `x_t`
this moves to the nearest weights with zero loss on the current example. A zero input has hinge
loss `1` for every `w` and leaves the weights unchanged, since `τ_t = 0` when `x_t = 0` (division
by zero gives `0`).

## Main results

* `sum_loss_le`: for every comparison vector `u`, with `ℓ_t = ℓ_t(w_t)` and `ℓ*_t = ℓ_t(u)`,
  `∑_{t<T} (ℓ_t² - 2 ℓ_t ℓ*_t) / ‖x_t‖² ≤ ‖u‖²`; if `u` has zero loss on every round and
  `‖x_t‖ ≤ R`, then `∑ ℓ_t² ≤ R² ‖u‖²`, and the number of rounds with `s_t ⟪w_t, x_t⟫ ≤ 0` is at
  most `R² ‖u‖²`.
* `sqrt_sum_loss_sq_le`: for unit inputs, `√(∑ ℓ_t²) ≤ ‖u‖ + 2 √(∑ (ℓ*_t)²)`.

## Implementation notes

* One round decreases `‖w_t - u‖²` by at least `(ℓ_t² - 2 ℓ_t ℓ*_t) / ‖x_t‖²`
  (`le_dist_sq_sub_dist_sq`), which telescopes; the corollaries follow with `ℓ*_t = 0`, and with
  the Cauchy–Schwarz inequality for sums and a quadratic inequality for unit inputs.
* The examples are sequences `x : ℕ → E` and `y : ℕ → Bool`, and the rounds `t < T`. A round counts
  as a mistake when `s_t ⟪w_t, x_t⟫ ≤ 0`, the convention of `CSLibExt.MachineLearning.Perceptron`.

## References

* K. Crammer, O. Dekel, J. Keshet, S. Shalev-Shwartz and Y. Singer, *Online Passive-Aggressive
  Algorithms*, Journal of Machine Learning Research, 2006 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PassiveAggressive

open Finset
open scoped RealInnerProductSpace

open Cslib.MachineLearning.Perceptron (sign sign_mul_sign)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The algorithm -/

-- The hinge loss of the weights `w` on the example `(x, y)`: `max(0, 1 - sign y ⟪w, x⟫)`.
@[nolint docBlame]
noncomputable def hinge (w x : E) (y : Bool) : ℝ :=
  max 0 (1 - sign y * ⟪w, x⟫)

-- One passive–aggressive step: `w + (ℓ / ‖x‖²) sign y x`, with `ℓ` the hinge loss of `w`.
@[nolint docBlame]
noncomputable def step (w x : E) (y : Bool) : E :=
  w + (hinge w x y / ‖x‖ ^ 2 * sign y) • x

-- The weights before round `t`, from `w_0 = 0`.
@[nolint docBlame]
noncomputable def weights (x : ℕ → E) (y : ℕ → Bool) : ℕ → E
  | 0 => 0
  | t + 1 => step (weights x y t) (x t) (y t)

-- The hinge loss is nonnegative.
theorem hinge_nonneg (w x : E) (y : Bool) : 0 ≤ hinge w x y := le_max_left _ _

-- The hinge loss on the zero input is `1`.
theorem hinge_zero_right (w : E) (y : Bool) : hinge w 0 y = 1 := by
  simp [hinge]

-- A round where `sign y ⟪w, x⟫ ≤ 0` has hinge loss at least `1`.
theorem one_le_hinge {w x : E} {y : Bool} (h : sign y * ⟪w, x⟫ ≤ 0) : 1 ≤ hinge w x y :=
  le_max_of_le_right (by linarith)

/-! ### One round -/

-- One round decreases the squared distance to `u` by at least `(ℓ² - 2 ℓ ℓ*) / ‖x‖²`.
theorem le_dist_sq_sub_dist_sq (w u x : E) (y : Bool) :
    (hinge w x y ^ 2 - 2 * hinge w x y * hinge u x y) / ‖x‖ ^ 2 ≤
      ‖w - u‖ ^ 2 - ‖step w x y - u‖ ^ 2 := by
  set s : ℝ := sign y
  set ℓ := hinge w x y
  set ℓs := hinge u x y
  have hℓ0 : 0 ≤ ℓ := hinge_nonneg w x y
  have hℓs : 1 - s * ⟪u, x⟫ ≤ ℓs := le_max_right _ _
  -- the key inequality: `ℓ (ℓ - ℓ* + s ⟪w - u, x⟫) ≤ 0`
  have key : ℓ * (ℓ - ℓs + s * ⟪w - u, x⟫) ≤ 0 := by
    rw [inner_sub_left]
    rcases max_choice 0 (1 - s * ⟪w, x⟫) with h | h
    · rw [show ℓ = 0 from h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hℓ0 (by linarith [show ℓ = _ from h])
  have hexp : ‖step w x y - u‖ ^ 2 =
      ‖w - u‖ ^ 2 + 2 * (ℓ / ‖x‖ ^ 2 * s) * ⟪w - u, x⟫ + (ℓ / ‖x‖ ^ 2 * s) ^ 2 * ‖x‖ ^ 2 := by
    rw [step, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hexp]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  have h2 : (ℓ / ‖x‖ ^ 2 * s) ^ 2 * ‖x‖ ^ 2 = ℓ / ‖x‖ ^ 2 * ℓ * (s * s) := by field_simp
  rw [h2, sign_mul_sign, div_le_iff₀ hn]
  field_simp
  linarith

/-! ### The bounds -/

-- The weights before round `t + 1`.
theorem weights_succ (x : ℕ → E) (y : ℕ → Bool) (t : ℕ) :
    weights x y (t + 1) = step (weights x y t) (x t) (y t) := rfl

-- The telescoped bound, for every comparison vector.
private theorem sum_sub_le (x : ℕ → E) (y : ℕ → Bool) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (hinge (weights x y t) (x t) (y t) ^ 2 -
        2 * hinge (weights x y t) (x t) (y t) * hinge u (x t) (y t)) / ‖x t‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  calc ∑ t ∈ range T, (hinge (weights x y t) (x t) (y t) ^ 2 -
        2 * hinge (weights x y t) (x t) (y t) * hinge u (x t) (y t)) / ‖x t‖ ^ 2
      ≤ ∑ t ∈ range T, (‖weights x y t - u‖ ^ 2 - ‖weights x y (t + 1) - u‖ ^ 2) :=
        sum_le_sum fun t _ => le_dist_sq_sub_dist_sq _ _ _ _
    _ = ‖weights x y 0 - u‖ ^ 2 - ‖weights x y T - u‖ ^ 2 :=
        sum_range_sub' (fun t => ‖weights x y t - u‖ ^ 2) T
    _ ≤ ‖u‖ ^ 2 := by
        simp only [weights, zero_sub, norm_neg]
        nlinarith [sq_nonneg ‖weights x y T - u‖]

/-- **Loss and mistake bounds of the passive–aggressive algorithm.** Let $E$ be a real inner
product space, and let $(x_t, y_t)_{t \ge 0}$ be examples with $x_t \in E$ and labels $y_t$ of
sign $s_t \in \{-1, 1\}$. For $w \in E$, the hinge loss of round $t$ is
$\ell_t(w) = \max(0, 1 - s_t \langle w, x_t \rangle)$. The passive–aggressive algorithm starts
from $w_0 = 0$ and sets $w_{t+1} = w_t + \tau_t s_t x_t$ with
$\tau_t = \ell_t(w_t) / \lVert x_t \rVert^2$, where $\tau_t = 0$ if $x_t = 0$. For a number of
rounds $T$ and a vector $u \in E$, write $\ell_t = \ell_t(w_t)$ and $\ell^\star_t = \ell_t(u)$.
Then:

1. $\sum_{t < T} (\ell_t^2 - 2 \ell_t \ell^\star_t) / \lVert x_t \rVert^2 \le \lVert u \rVert^2$,
   where a term with $x_t = 0$ counts as $0$;
2. if $\ell^\star_t = 0$ and $\lVert x_t \rVert \le R$ for every $t < T$, then
   $\sum_{t < T} \ell_t^2 \le R^2 \lVert u \rVert^2$, and the number of rounds $t < T$ with
   $s_t \langle w_t, x_t \rangle \le 0$ is at most $R^2 \lVert u \rVert^2$.

Source: derived here. Background: K. Crammer, O. Dekel, J. Keshet, S. Shalev-Shwartz and
Y. Singer, *Online Passive-Aggressive Algorithms*, Journal of Machine Learning Research, 2006 (not
read; unverified). -/
theorem sum_loss_le (x : ℕ → E) (y : ℕ → Bool) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (hinge (weights x y t) (x t) (y t) ^ 2 -
        2 * hinge (weights x y t) (x t) (y t) * hinge u (x t) (y t)) / ‖x t‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
    ∀ R : ℝ, (∀ t < T, hinge u (x t) (y t) = 0 ∧ ‖x t‖ ≤ R) →
      ∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2 ≤ R ^ 2 * ‖u‖ ^ 2 ∧
      (((range T).filter fun t => sign (y t) * ⟪weights x y t, x t⟫ ≤ 0).card : ℝ) ≤
        R ^ 2 * ‖u‖ ^ 2 := by
  refine ⟨sum_sub_le x y u T, fun R hR => ?_⟩
  have hsum : ∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2 ≤ R ^ 2 * ‖u‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sub_le x y u T) (sq_nonneg R))
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨h0, hle⟩ := hR t (mem_range.1 ht)
    have hx : x t ≠ 0 := fun hx => by simp [hx, hinge_zero_right] at h0
    rw [h0, mul_zero, sub_zero, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
  refine ⟨hsum, le_trans ?_ hsum⟩
  rw [natCast_card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  · exact one_le_pow₀ (one_le_hinge h)
  · exact sq_nonneg _

/-- **Loss bound of the passive–aggressive algorithm on unit inputs.** Let $E$ be a real inner
product space, and let $(x_t, y_t)_{t \ge 0}$ be examples with $x_t \in E$ and labels $y_t$ of
sign $s_t \in \{-1, 1\}$. For $w \in E$, the hinge loss of round $t$ is
$\ell_t(w) = \max(0, 1 - s_t \langle w, x_t \rangle)$. The passive–aggressive algorithm starts
from $w_0 = 0$ and sets $w_{t+1} = w_t + \tau_t s_t x_t$ with
$\tau_t = \ell_t(w_t) / \lVert x_t \rVert^2$, where $\tau_t = 0$ if $x_t = 0$. For a number of
rounds $T$ and a vector $u \in E$, write $\ell_t = \ell_t(w_t)$ and $\ell^\star_t = \ell_t(u)$. If
$\lVert x_t \rVert = 1$ for every $t < T$, then

$$\sqrt{\sum_{t < T} \ell_t^2} \le \lVert u \rVert + 2 \sqrt{\sum_{t < T} (\ell^\star_t)^2}.$$

Source: derived here. Background: K. Crammer, O. Dekel, J. Keshet, S. Shalev-Shwartz and
Y. Singer, *Online Passive-Aggressive Algorithms*, Journal of Machine Learning Research, 2006 (not
read; unverified). -/
theorem sqrt_sum_loss_sq_le (x : ℕ → E) (y : ℕ → Bool) (u : E) (T : ℕ)
    (hx : ∀ t < T, ‖x t‖ = 1) :
    √(∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2) ≤
      ‖u‖ + 2 * √(∑ t ∈ range T, hinge u (x t) (y t) ^ 2) := by
  set A := √(∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2) with hA_def
  set B := √(∑ t ∈ range T, hinge u (x t) (y t) ^ 2) with hB_def
  have hA2 : A ^ 2 = ∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  -- on unit inputs the telescoped bound is `A² - 2 ∑ ℓ_t ℓ*_t ≤ ‖u‖²`
  have hmain := sum_sub_le x y u T
  rw [sum_congr rfl fun t ht => by rw [hx t (mem_range.1 ht), one_pow, div_one, mul_assoc],
    sum_sub_distrib, ← mul_sum, ← hA2] at hmain
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range T)
    (fun t => hinge (weights x y t) (x t) (y t)) (fun t => hinge u (x t) (y t))
  by_contra! hlt
  nlinarith [mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _ : 0 ≤ A), norm_nonneg u,
    (Real.sqrt_nonneg _ : 0 ≤ B)]

end Cslib.MachineLearning.PassiveAggressive
