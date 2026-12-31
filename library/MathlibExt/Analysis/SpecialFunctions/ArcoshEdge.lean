/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Tactic.Ring

/-! # The inverse hyperbolic cosine near one -/

open Filter Real Topology

namespace MathlibExt

-- Before division, the comparison tanh u ≤ u ≤ sinh u also applies at u = 0.
private lemma arcosh_bounds_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    √(2 + x) / (1 + x) * √x ≤ arcosh (1 + x) ∧ arcosh (1 + x) ≤ √(2 + x) * √x := by
  have h1 : 1 ≤ 1 + x := le_add_of_nonneg_right hx
  have hu := arcosh_nonneg h1
  have hs : √((1 + x) ^ 2 - 1) = √(2 + x) * √x := by
    rw [show (1 + x) ^ 2 - 1 = (2 + x) * x by ring, sqrt_mul' _ hx]
  constructor
  · rw [div_mul_eq_mul_div, ← hs, ← tanh_arcosh h1]
    exact (le_abs_self _).trans ((abs_tanh_le_abs _).trans (abs_of_nonneg hu).le)
  · rw [← hs, ← sinh_arcosh h1]
    exact self_le_sinh_iff.mpr hu

/-- **Square-root bounds for the inverse hyperbolic cosine at one.** For every $x>0$,
$\operatorname{arcosh}(1+x)/\sqrt{x}$ lies between $\sqrt{2+x}/(1+x)$ and $\sqrt{2+x}$.
Both bounds equal $\sqrt{2}$ at zero, so the quotient tends to $\sqrt{2}$ from the right.
Before division all three terms vanish at zero. The quotient bounds exclude zero because
Lean assigns $0/0$ the value zero, which violates the lower bound. -/
public theorem arcosh_add_one_sqrt_bounds :
    (∀ x : ℝ, 0 < x → √(2 + x) / (1 + x) ≤ arcosh (1 + x) / √x ∧
      arcosh (1 + x) / √x ≤ √(2 + x)) ∧
    Tendsto (fun x : ℝ ↦ arcosh (1 + x) / √x) (𝓝[>] 0) (𝓝 (√2)) := by
  have bounds (x : ℝ) (hx : 0 < x) :=
    (and_congr (le_div_iff₀ (sqrt_pos.2 hx)) (div_le_iff₀ (sqrt_pos.2 hx))).mpr
      (arcosh_bounds_mul_sqrt hx.le)
  refine ⟨bounds, ?_⟩
  have h : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi : Tendsto (fun x : ℝ ↦ √(2 + x)) (𝓝[>] 0) (𝓝 (√2)) := by
    simpa using (h.const_add 2).sqrt
  have lo : Tendsto (fun x : ℝ ↦ √(2 + x) / (1 + x)) (𝓝[>] 0) (𝓝 (√2)) := by
    simpa [Pi.div_def] using hi.div (h.const_add 1) (by simp)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (hp.mono fun x hx ↦ (bounds x hx).1) (hp.mono fun x hx ↦ (bounds x hx).2)

end MathlibExt
