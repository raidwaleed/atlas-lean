/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Welfare.SecondBest

/-!
# Tests of the Lipsey–Lancaster theorem

The three-good specialization has one remaining condition. Test both directions of its
criterion and the strict welfare loss separately from the first-best problem.
-/

open Economics.SecondBest MathlibExt.Probability.FokkerPlanck

variable (F Φ : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (hΦ : ContDiff ℝ 2 Φ)
  (x : Fin 3 → ℝ)

include hF hΦ in
example (hx : x ∈ ratioDomain le_rfl F Φ) (hz : Φ x = 0)
    (hm : IsLocalMaxOn F {z | Φ z = 0} x) :
    grad F x 1 / grad F x 2 = grad Φ x 1 / grad Φ x 2 :=
  first_best le_rfl F Φ hF hΦ x hx hz hm 1 (by decide)

include hF hΦ in
example (k : ℝ) (hk : k ≠ 1) (hx : x ∈ feasible le_rfl F Φ k)
    (hm : IsLocalMaxOn F (feasible le_rfl F Φ k) x) (h₁ : grad Φ x 0 ≠ 0)
    (hind : LinearIndependent ℝ ![grad Φ x, grad (distortion le_rfl F Φ k) x]) :
    let Q := distortion le_rfl F Φ k
    grad F x 1 / grad F x 2 = grad Φ x 1 / grad Φ x 2 ↔
      grad Q x 1 * grad Φ x 2 = grad Q x 2 * grad Φ x 1 := by
  obtain ⟨μ, θ, _, he⟩ := multipliers le_rfl F Φ hF hΦ k hk x hx hm h₁ hind
  have h := paretian_iff le_rfl F Φ hF hΦ k hk x hx hm h₁ hind μ θ he 1 (by decide) (by decide)
  refine ⟨fun hr => (h.mp hr).2, fun hc => h.mpr ⟨?_, hc⟩⟩
  intro heq
  apply hx.1.1
  rw [he, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, heq,
    neg_mul, neg_add_cancel]

example : ∃ (G Ψ : (Fin 3 → ℝ) → ℝ) (k : ℝ) (a b : Fin 3 → ℝ),
    a ∈ feasible le_rfl G Ψ k ∧ b ∈ feasible le_rfl G Ψ k ∧
    (satisfied le_rfl G Ψ a).card < (satisfied le_rfl G Ψ b).card ∧ G b < G a := by
  obtain ⟨G, Ψ, k, a, b, _, _, _, hf, _, hc, hl⟩ := more_conditions_lower_welfare
  exact ⟨G, Ψ, k, a, b, (hf a (by simp)).1, (hf b (by simp)).1, hc, hl⟩
