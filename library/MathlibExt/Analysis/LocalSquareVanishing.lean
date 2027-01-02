/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Function.LocalLpMembership
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Vanishing to infinite order in local L²

We write the dimension as `n + 1` to range over all positive dimensions. The ball integrals
use Lebesgue measure, so changing a function on a null set does not affect the condition.
-/

@[expose] public section

open MeasureTheory Metric Set
open MathlibExt.MeasureTheory.Function.LocalLpMembership

namespace LocalSquareVanishing

variable {n : ℕ}

/-- **Vanishing to infinite order.** A complex function `f` on a positive-dimensional
Euclidean space vanishes to infinite order at `x` if it is locally square-integrable and,
for each positive integer `k`, there is a real constant `c` such that the integral of `‖f‖²`
over the open ball centered at `x` of radius `r` is strictly less than `c * r ^ k` for every
`0 < r < 1`.

Source: the repository page `vanishing-to-infinite-order.md` credits Louis Garrigue,
*Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem*,
Math. Phys. Anal. Geom. 21 (2018), article 27 (§1.1, definition following Theorem 1.1)
(not read; unverified), and [arXiv:1804.07564v7](https://arxiv.org/abs/1804.07564v7)
(§1.1, same definition) (not read; unverified). -/
def VanishesToInfiniteOrder (f : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  MemLpLoc f 2 univ volume ∧ ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
    (∫ y in ball x r, ‖f y‖ ^ 2) < c * r ^ k

variable {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} {x : EuclideanSpace ℝ (Fin (n + 1))}

/-- Two complex functions equal Lebesgue almost everywhere vanish to infinite order at
exactly the same points. -/
theorem vanishesToInfiniteOrder_congr (hfg : f =ᵐ[volume] g) :
    VanishesToInfiniteOrder f x ↔ VanishesToInfiniteOrder g x := by
  unfold VanishesToInfiniteOrder MemLpLoc
  refine and_congr (forall₃_congr fun K _ _ => memLp_congr_ae (ae_restrict_of_ae hfg)) ?_
  have h (r : ℝ) : (∫ y in ball x r, ‖f y‖ ^ 2) = ∫ y in ball x r, ‖g y‖ ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hfg] with y hy
    simp only [hy]
  simp_rw [h]

/-- For a locally square-integrable complex function, vanishing to infinite order at `x` is
equivalent to the following conditions. The squared norm is integrable on every ball about
`x`, and for each positive integer `k` there exists `c > 0` such that its integral over every
such ball of radius `0 < r < 1` is at most `c * r ^ k`. -/
theorem vanishesToInfiniteOrder_iff (hf : MemLpLoc f 2 univ volume) :
    VanishesToInfiniteOrder f x ↔
      (∀ r : ℝ, IntegrableOn (fun y => ‖f y‖ ^ 2) (ball x r)) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫ y in ball x r, ‖f y‖ ^ 2) ≤ c * r ^ k := by
  constructor
  · intro h
    constructor
    · intro r
      have hK := hf _ (subset_univ _) (isCompact_closedBall x r)
      exact IntegrableOn.mono_set (hK.integrable_norm_pow (p := 2) two_ne_zero)
        ball_subset_closedBall
    · intro k hk
      obtain ⟨c, hc⟩ := h.2 k hk
      refine ⟨max c 1, zero_lt_one.trans_le (le_max_right _ _), fun r hr => ?_⟩
      exact (hc r hr).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.1.le k))
  · rintro ⟨_, h⟩
    refine ⟨hf, fun k hk => ?_⟩
    obtain ⟨c, _, hc⟩ := h k hk
    exact ⟨c + 1, fun r hr => (hc r hr).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_of_pos_right c zero_lt_one) (pow_pos hr.1 k))⟩

end LocalSquareVanishing
