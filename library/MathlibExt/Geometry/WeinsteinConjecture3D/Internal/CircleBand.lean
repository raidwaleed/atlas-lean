/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSets
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleCerami
import Mathlib.Tactic

/-!
# Comparing min-max levels on a band

Truncating the second component at large parameters lets us transport every point of a family, even
though the gradient estimates are available only on a band.
-/

@[expose] public section

open Metric Module Set

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [MeasurableSpace U] [BorelSpace U]

/- **Transport of a family.** Suppose a circle-invariant differentiable homotopy with continuous
derivative fixes the values at zero second component, and its time derivative has a quadratic bound
everywhere. On a band of width `L` assume one of the partial derivative bounds below for large
second component. If shrinking the second component outside a smaller band does not raise the final
value above its maximum with `a`, a family on which the final value is at most `a` gives one on
which the initial value is at most `a + C ρ² + ε`. The gap between the bands covers the transition
of the cutoff and twice the horizontal speed. -/
private theorem exists_transported_family {H : ℝ} {k K : ℕ} {F : ℝ × (U × W) → ℝ}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hinv : ∀ t u w, ∀ z : ℂ, ‖z‖ = 1 → F (t, (u, z • w)) = F (t, (u, w)))
    (hfix : ∀ t u, F (t, (u, 0)) = F (0, (u, 0))) {ρ γ C L L₀ a : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hL₀ : 0 ≤ L₀) (hL : L₀ + 1 + 2 * C / γ ≤ L)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ρ ≤ ‖w‖ →
      γ * ‖w‖ ≤ ‖fderiv ℝ (fun y ↦ F (t, (u, y))) w‖ ∨
        γ * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (fun y ↦ F (t, (y, w))) u‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W),
      |deriv (fun s ↦ F (s, (u, w))) t| ≤ C * ‖w‖ ^ 2)
    (hshrink : ∀ u w, L₀ ≤ ‖u‖ → ∀ s ∈ Icc (0 : ℝ) 1,
      F (1, (u, s • w)) ≤ max (F (1, (u, w))) a)
    {P : Set (U × EuclideanSpace ℂ (Fin K))} {g : U × EuclideanSpace ℂ (Fin K) → U × W}
    (hp : IsParam k P) (hne : P.Nonempty) (hg : IsFamily H P g)
    (hmax : ∀ q ∈ P, F (1, g q) ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ g', IsFamily H P g' ∧ ∀ q ∈ P, F (0, g' q) ≤ a + C * ρ ^ 2 + ε := by
  obtain ⟨q₀, hq₀⟩ := hne
  let ψ := fun u : U => max 0 (min 1 (L₀ + 1 - ‖u‖))
  let S := fun x : U × W => (x.1, ψ x.1 • x.2)
  have hS : Continuous S := by unfold S ψ; fun_prop
  have hs (q) (hq : q ∈ P) : F (1, S (g q)) ≤ a := by
    rcases le_total L₀ ‖(g q).1‖ with h | h
    · exact (hshrink _ (g q).2 h (ψ (g q).1)
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans
        (max_le (hmax q hq) le_rfl)
    · have h1 : ψ (g q).1 = 1 := by
        unfold ψ
        rw [min_eq_left (by linarith : 1 ≤ L₀ + 1 - ‖(g q).1‖), max_eq_right zero_le_one]
      simpa [S, h1] using hmax q hq
  obtain ⟨R, hR⟩ := hp.isCompact.exists_bound_of_continuousOn
    (hS.comp_continuousOn hg.continuousOn)
  obtain ⟨Φ, hc, he, hzero, ht⟩ := band_transport hF hF' hinv hfix hρ hγ hC
    (by linarith : 2 * C / γ < L) hgrad (fun t h u w _ _ => htime t h u w)
    (fun t h u w _ hw => (htime t h u w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hC))
    a R ((norm_nonneg _).trans (hR _ hq₀)) hε
  refine ⟨Φ ∘ S ∘ g, ⟨hc.comp_continuousOn (hS.comp_continuousOn hg.continuousOn), ?_, ?_⟩,
    fun q hq ↦ ?_⟩
  · intro q hq z hz
    simp only [Function.comp_apply, hg.equivariant q hq z hz, S]
    rw [smul_comm (ψ _) z]
    exact he (S (g q)) z hz
  · intro q hq h
    simp [hg.boundary _ hq h, S, hzero]
  · change F (0, Φ (S (g q))) ≤ _
    rcases le_total ‖(g q).1‖ (L₀ + 1) with h | h
    · exact ht _ (hR _ hq) (hs q hq) (Or.inr (by change ‖(g q).1‖ + _ ≤ L; linarith))
    · have hzero' : ψ (g q).1 = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))
      have hx : S (g q) = ((g q).1, 0) := by simp [S, hzero']
      have hh := hs q hq
      rw [hx, hfix] at hh
      rw [hx, hzero]
      linarith [mul_nonneg hC (sq_nonneg ρ)]

/- **Transport of a lower bound.** Under the hypotheses of `exists_transported_family`, with
shrinking at a level `β' < β - C ρ²`, a common lower bound `β` for the initial function on all
families of order `k` gives the lower bound `β - C ρ²` for the final function. -/
theorem IsSetBound.of_band {H : ℝ} {k : ℕ} {F : ℝ × (U × W) → ℝ}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hinv : ∀ t u w, ∀ z : ℂ, ‖z‖ = 1 → F (t, (u, z • w)) = F (t, (u, w)))
    (hfix : ∀ t u, F (t, (u, 0)) = F (0, (u, 0))) {ρ γ C L L₀ β β' : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hL₀ : 0 ≤ L₀) (hL : L₀ + 1 + 2 * C / γ ≤ L)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ρ ≤ ‖w‖ →
      γ * ‖w‖ ≤ ‖fderiv ℝ (fun y ↦ F (t, (u, y))) w‖ ∨
        γ * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (fun y ↦ F (t, (y, w))) u‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W),
      |deriv (fun s ↦ F (s, (u, w))) t| ≤ C * ‖w‖ ^ 2)
    (hshrink : ∀ u w, L₀ ≤ ‖u‖ → ∀ s ∈ Icc (0 : ℝ) 1,
      F (1, (u, s • w)) ≤ max (F (1, (u, w))) β') (hβ' : β' < β - C * ρ ^ 2)
    (hβ : IsSetBound H k (fun x => F (0, x)) β) :
    IsSetBound H k (fun x => F (1, x)) (β - C * ρ ^ 2) := by
  intro K P g hp hg
  obtain ⟨q₀, hq₀, -⟩ := hβ K P g hp hg
  have hc : ContinuousOn (fun q => F (1, g q)) P :=
    hF.continuous.comp_continuousOn (continuousOn_const.prodMk hg.continuousOn)
  obtain ⟨q, hq, hmax⟩ := hp.isCompact.exists_isMaxOn ⟨q₀, hq₀⟩ hc
  refine ⟨q, hq, ?_⟩
  change β - C * ρ ^ 2 ≤ F (1, g q)
  by_contra! hbad
  set a := max (F (1, g q)) β' with ha
  have hab : a < β - C * ρ ^ 2 := max_lt hbad hβ'
  obtain ⟨g', hg', h⟩ := exists_transported_family hF hF' hinv hfix hρ hγ hC hL₀ hL hgrad htime
    (a := a) (fun u w hu s hs ↦ (hshrink u w hu s hs).trans (max_le_max le_rfl (le_max_right _ _)))
    hp ⟨q₀, hq₀⟩ hg (fun x hx ↦ (hmax hx).trans (le_max_left _ _))
    (show 0 < (β - C * ρ ^ 2 - a) / 2 by linarith)
  obtain ⟨x, hx, hβx⟩ := hβ K P g' hp hg'
  linarith [h x hx]

omit [FiniteDimensional ℝ U] in
/- For `H > 0`, a function bounded below by `β` on a subspace of the second factor of codimension
at most `k` is bounded below by `β` somewhere on every family of order `k`. -/
theorem isSetBound_of_subspace {H : ℝ} (hH : 0 < H) {k : ℕ} {f : U × W → ℝ} {β : ℝ}
    (N : Submodule ℂ W) (hN : finrank ℂ W ≤ finrank ℂ N + k) (hβ : ∀ w ∈ N, β ≤ f (0, w)) :
    IsSetBound H k f β := by
  intro K P g hp hg
  obtain ⟨q, hq, h⟩ := hg.exists_mem hH hp N hN
  refine ⟨q, hq, ?_⟩
  rw [show g q = (0, (g q).2) from Prod.ext h.1 rfl]
  exact hβ _ h.2

/- **Comparison of values.** Suppose a circle-invariant differentiable homotopy with continuous
derivative fixes the values at zero second component, and its time derivative has a quadratic bound
everywhere. On a band of width `L` assume one of the partial derivative bounds below for large
second component. If shrinking the second component outside a smaller band does not raise the final
value above its maximum with a common lower bound `β`, the initial level is at most the final level
plus `C ρ²`. The gap between the bands covers the transition of the cutoff and twice the horizontal
speed. -/
theorem setValue_le_of_band {H : ℝ} {k : ℕ} {F : ℝ × (U × W) → ℝ}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hinv : ∀ t u w, ∀ z : ℂ, ‖z‖ = 1 → F (t, (u, z • w)) = F (t, (u, w)))
    (hfix : ∀ t u, F (t, (u, 0)) = F (0, (u, 0))) {ρ γ C L L₀ β : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hL₀ : 0 ≤ L₀) (hL : L₀ + 1 + 2 * C / γ ≤ L)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ρ ≤ ‖w‖ →
      γ * ‖w‖ ≤ ‖fderiv ℝ (fun y ↦ F (t, (u, y))) w‖ ∨
        γ * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (fun y ↦ F (t, (y, w))) u‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W),
      |deriv (fun s ↦ F (s, (u, w))) t| ≤ C * ‖w‖ ^ 2)
    (hβ₀ : IsSetBound H k (fun x => F (0, x)) β)
    (hβ₁ : IsSetBound H k (fun x => F (1, x)) β)
    (hshrink : ∀ u w, L₀ ≤ ‖u‖ → ∀ s ∈ Icc (0 : ℝ) 1,
      F (1, (u, s • w)) ≤ max (F (1, (u, w))) β) :
    setValue H k (fun x => F (0, x)) ≤ setValue H k (fun x => F (1, x)) + C * ρ ^ 2 := by
  let levels (t : ℝ) := {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
    (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P ∧ IsFamily H P g ∧ ∀ q ∈ P, F (t, g q) ≤ c}
  have hb : BddBelow (levels 0) := by
    refine ⟨β, ?_⟩
    rintro c ⟨K, P, g, hp, hg, hmax⟩
    obtain ⟨q, hq, h⟩ := hβ₀ K P g hp hg
    exact h.trans (hmax q hq)
  have hne : (levels 1).Nonempty := by
    obtain ⟨P, hp⟩ := exists_param_of_le (U := U) (k := k) le_rfl
    let g := fun q : U × EuclideanSpace ℂ (Fin (k + 1)) => (H • q.1, (0 : W))
    have hg : Continuous g := by unfold g; fun_prop
    have hc : Continuous fun q => F (1, g q) := hF.continuous.comp (continuous_const.prodMk hg)
    obtain ⟨a, ha⟩ := (hp.isCompact.image hc).bddAbove
    exact ⟨a, k + 1, P, g, hp, ⟨hg.continuousOn, by simp [g], fun _ _ _ => rfl⟩,
      fun q hq => ha ⟨q, hq, rfl⟩⟩
  change sInf (levels 0) ≤ sInf (levels 1) + C * ρ ^ 2
  rw [← sub_le_iff_le_add]
  apply le_csInf hne
  rintro a ⟨K, P, g, hp, hg, hmax⟩
  obtain ⟨q₀, hq₀, hq₀'⟩ := hβ₁ K P g hp hg
  have hβa : β ≤ a := hq₀'.trans (hmax q₀ hq₀)
  by_contra! hout
  let ε := (sInf (levels 0) - C * ρ ^ 2 - a) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hout)
  obtain ⟨g', hg', h⟩ := exists_transported_family hF hF' hinv hfix hρ hγ hC hL₀ hL hgrad htime
    (a := a) (fun u w hu s hs ↦ (hshrink u w hu s hs).trans (max_le_max le_rfl hβa))
    hp ⟨q₀, hq₀⟩ hg hmax hε
  have hlevel : a + C * ρ ^ 2 + ε ∈ levels 0 := ⟨K, P, g', hp, hg', h⟩
  have hle := csInf_le hb hlevel
  unfold ε at hle
  linarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
