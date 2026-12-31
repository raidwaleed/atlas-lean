/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.IntervalPropagation
public import MathlibExt.Analysis.FractalUncertainty.JetWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative propagation for the logarithmic derivative class

At each requested precision only a finite list of derivative bounds enters the estimate.
The interval where the function is known to be small can be arbitrarily short.
-/

open Real Set

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given `A,δ > 0` and `0 < r ≤ 1`, there are `N` and `C > 0` such that if successive
derivatives through order `N+1` on `[0,1]` have norms at most `B * jetWeight A j` at
order `j` and the function has norm at most `D` on `[0,r]`, with `B,D ≥ 0`, its norm
at one is at most `B δ + C D`. -/
public theorem log_propagation {A δ r : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 0 ≤ B → 0 ≤ D → ∀ f : ℕ → ℝ → E,
      (∀ j ≤ N, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t) →
      (∀ j ≤ N + 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f j t‖ ≤ B * jetWeight A j) →
      (∀ t ∈ Icc (0 : ℝ) r, ‖f 0 t‖ ≤ D) → ‖f 0 1‖ ≤ B * δ + C * D := by
  let W := jetWeight (2 * A)
  let L := (2 * (2 * A) * exp 1 ^ 2)⁻¹
  let s := fun n ↦ L * (jetScale (n + 1))⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hW (j : ℕ) : 0 < W j := pow_pos (mul_pos (by positivity) (jetScale_pos _)) _
  have hs (j : ℕ) : 0 ≤ s j := mul_nonneg hL.le (inv_nonneg.mpr (jetScale_pos _).le)
  have hdiv : ¬Summable s := fun h ↦ not_summable_inv_jetScale
    ((summable_nat_add_iff 1).mp ((summable_mul_left_iff hL.ne').mp h))
  have he (n j : ℕ) (hj : j ≤ n) : W (j + 1) * s n ≤ W j / 2 := by
    have h₁ : W (j + 1) ≤ 2 * A * exp 1 ^ 2 * jetScale (n + 1) * W j := by
      refine (jetWeight_succ_le (by positivity : 0 < 2 * A) j).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (jetScale_mono (Nat.succ_le_succ hj)) (by positivity)) (hW j).le
    refine (mul_le_mul_of_nonneg_right h₁ (hs n)).trans_eq ?_
    have hpos := jetScale_pos (n + 1)
    unfold s L
    field_simp
  obtain ⟨N, η, hη, h⟩ := interval_propagation (E := E) hW hs he hdiv hδ hr hr'
  refine ⟨N, η⁻¹, by positivity, ?_⟩
  intro B D hB hD f hd hb hf
  by_cases hsmall : D ≤ B * η
  · refine (h B hB f hd ?_ (fun t ht ↦ (hf t ht).trans hsmall)).trans
      (le_add_of_nonneg_right (by positivity))
    intro j hj t ht
    refine (hb j hj t ht).trans_eq ?_
    unfold W jetWeight
    rw [mul_assoc B, ← mul_pow]
    ring_nf
  have h₀ := hb 0 (Nat.zero_le _) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [jetWeight, pow_zero, mul_one] at h₀
  exact h₀.trans (le_add_of_nonneg_of_le (mul_nonneg hB hδ.le)
    ((le_inv_mul_iff₀' hη).mpr (le_of_not_ge hsmall)))

end FractalUncertainty
