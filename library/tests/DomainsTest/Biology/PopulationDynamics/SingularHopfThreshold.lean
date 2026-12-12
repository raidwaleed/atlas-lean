/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SingularHopfThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the critical threshold near a singular Hopf bifurcation -/

@[expose] public section

open LienardFirstArc Set SingularHopfSeparatrix

/-! ### The formulas written out -/

-- The nonlinearity of the frozen planar system with a factor `u` taken out.
example (δ α F₁₃ F₁₁₁ lam u : ℝ) : frozenDrift δ α F₁₃ F₁₁₁ lam u =
    (δ * (α + F₁₃ * lam) + u / 2 + δ / 6 * F₁₁₁ * u ^ 2) * u := by
  rw [frozenDrift]
  ring

example (δ α F₁₃ F₁₁₁ lam u : ℝ) : frozenDriftDeriv δ α F₁₃ F₁₁₁ lam u =
    δ * (α + F₁₃ * lam) + u + δ / 2 * F₁₁₁ * u ^ 2 := by
  rw [frozenDriftDeriv]
  ring

-- The three-dimensional normal form at `(u, v, w)`.
example (δ α F₁₃ F₁₁₁ H₃ H₁₁ u v w : ℝ) : normalFormJet δ α F₁₃ F₁₁₁ H₃ H₁₁ (u, v, w) =
    (v + u ^ 2 / 2 + δ * (α * u + F₁₃ * u * w + F₁₁₁ * u ^ 3 / 6), -u,
      δ * (H₃ * w + H₁₁ * u ^ 2 / 2)) := by
  simp only [normalFormJet, frozenDrift, Prod.mk.injEq, and_true]
  ring

-- A first arc from the height `vlam`, with the orbital equation only inside `(0, U)`.
example (δ α F₁₃ F₁₁₁ lam vlam U : ℝ) (q : ℝ → ℝ) :
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = vlam ↔
      0 < vlam ∧ 0 < U ∧ q 0 = vlam ∧ ContinuousOn q (Icc 0 U) ∧
        (∀ u ∈ Ico 0 U, 0 < q u + frozenDrift δ α F₁₃ F₁₁₁ lam u) ∧
        q U + frozenDrift δ α F₁₃ F₁₁₁ lam U = 0 ∧
        ∀ u ∈ Ioo 0 U, HasDerivAt q (-u / (q u + frozenDrift δ α F₁₃ F₁₁₁ lam u)) u := by
  rw [isFirstArc_iff (continuous_iff_continuousAt.2 fun u =>
    (hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam u).continuousAt)]
  constructor
  · rintro ⟨⟨hU, hq, hpos, hturn, hd⟩, rfl⟩
    refine ⟨?_, hU, rfl, hq, hpos, hturn, hd⟩
    simpa [frozenDrift] using hpos 0 ⟨le_rfl, hU⟩
  · rintro ⟨-, hU, h0, hq, hpos, hturn, hd⟩
    exact ⟨⟨hU, hq, hpos, hturn, hd⟩, h0⟩

/-! ### The threshold at `δ = 1/10`, `α = F₁₃ = 1`, `F₁₁₁ = -1` -/

-- It is positive, and it falls from the level `-1/4` to the level `0`.
example : 0 < vStar (1 / 10) 1 1 (-1) (-1 / 4) :=
  vStar_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : vStar (1 / 10) 1 1 (-1) 0 < vStar (1 / 10) 1 1 (-1) (-1 / 4) :=
  vStar_lt_vStar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The separatrix exists and touches the inflection curve at `u = 10`.
example : ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc (frozenDrift (1 / 10) 1 1 (-1) (-1 / 4)) q U ∧
    q 0 = vStar (1 / 10) 1 1 (-1) (-1 / 4) ∧ 10 < U ∧
      q 10 = vMinus (1 / 10) 1 1 (-1) (-1 / 4) 10 := by
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hF : (-1 : ℝ) < 0 := by norm_num
  have h₀ : (1 / 10 : ℝ) * (1 + 1 * (-1 / 4)) < 2 := by norm_num
  have h₂ : 2 < (1 / 10 : ℝ) * (1 + 1 * (-1 / 4)) - 1 / (2 * (1 / 10) * -1) := by norm_num
  obtain ⟨q, U, hq, hq0⟩ := exists_frozenFirstArc hδ hF 1 1 (-1 / 4) (vStar_pos hδ hF h₀ h₂)
  have h := separatrix_tangent_inflection_of_lt hδ hF h₀ h₂ hq hq0
  rw [show (-1 : ℝ) / (1 / 10 * -1) = 10 by norm_num] at h
  exact ⟨q, U, hq, hq0, h.1.2, h.2.1⟩

-- First arcs of both types exist: the separatrix is of Type I, and some higher arc is of Type II.
example : ∃ (q₁ q₂ : ℝ → ℝ) (U₁ U₂ : ℝ),
    IsFirstArc (frozenDrift (1 / 10) 1 1 (-1) (-1 / 4)) q₁ U₁ ∧ IsTypeIArc U₁ q₁ ∧
    IsFirstArc (frozenDrift (1 / 10) 1 1 (-1) (-1 / 4)) q₂ U₂ ∧ IsTypeIIArc U₂ q₂ ∧
      q₁ 0 < q₂ 0 := by
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hF : (-1 : ℝ) < 0 := by norm_num
  have h₀ : (1 / 10 : ℝ) * (1 + 1 * (-1 / 4)) < 2 := by norm_num
  have h₂ : 2 < (1 / 10 : ℝ) * (1 + 1 * (-1 / 4)) - 1 / (2 * (1 / 10) * -1) := by norm_num
  have hpos := vStar_pos hδ hF h₀ h₂
  obtain ⟨V, hV, h⟩ := isTypeIIArc_iff hδ hF h₀ h₂
  obtain ⟨v, hv₁, hv₂⟩ := exists_between hV
  obtain ⟨q₁, U₁, hq₁, h₁⟩ := exists_frozenFirstArc hδ hF 1 1 (-1 / 4) hpos
  obtain ⟨q₂, U₂, hq₂, h₂'⟩ := exists_frozenFirstArc hδ hF 1 1 (-1 / 4) (hpos.trans hv₁)
  exact ⟨q₁, q₂, U₁, U₂, hq₁,
    (h q₁ U₁ hq₁).2.2 fun hII => by linarith [((h q₁ U₁ hq₁).1.1 hII).1], hq₂,
    (h q₂ U₂ hq₂).1.2 (by rw [h₂']; exact ⟨hv₁, hv₂⟩), by rw [h₁, h₂']; exact hv₁⟩

/-! ### The two lemmas with a bound on `δ` for each level or unfolding -/

example {α F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0) (hα : 0 < α) :
    ∀ lam ∈ Ioc (lamH α F₁₃) 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (U : ℝ) (q : ℝ → ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U → q 0 = vStar δ α F₁₃ F₁₁₁ lam →
        -1 / (δ * F₁₁₁) ∈ Ioo 0 U ∧
          q (-1 / (δ * F₁₁₁)) = vMinus δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) ∧
          deriv q (-1 / (δ * F₁₁₁)) = deriv (vMinus δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) := by
  obtain ⟨δ₀, hδ₀, h⟩ := separatrix_tangent_inflection hF₁₃ hF hα
  exact fun lam hlam => ⟨δ₀, hδ₀, fun δ hδ U q hq hq0 => (h δ hδ lam hlam).2 q U hq hq0⟩

example {F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0) :
    (∀ α > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
        StrictAntiOn (vStar δ α F₁₃ F₁₁₁) (Ioc (lamH α F₁₃) 0)) ∧
      ∀ lam ≤ 0, ∀ αmax > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
        StrictAntiOn (fun α => vStar δ α F₁₃ F₁₁₁ lam)
          {α | 0 < α ∧ α ≤ αmax ∧ lamH α F₁₃ < lam} := by
  constructor
  · intro α hα
    obtain ⟨δ₀, hδ₀, h⟩ := vStar_strictAntiOn hF₁₃ hF hα
    exact ⟨δ₀, hδ₀, fun δ hδ => (h δ hδ).1 α ⟨hα, le_rfl⟩⟩
  · intro lam hlam αmax hαmax
    obtain ⟨δ₀, hδ₀, h⟩ := vStar_strictAntiOn hF₁₃ hF hαmax
    exact ⟨δ₀, hδ₀, fun δ hδ => (h δ hδ).2 lam hlam⟩

/-! ### The sets of the three-dimensional criterion -/

-- The singular canard leaves `(0, 1)` and passes through `(2, -1)`.
example : ((0 : ℝ), (1 : ℝ)) ∈ SingularCanard ∧ ((2 : ℝ), (-1 : ℝ)) ∈ SingularCanard := by
  norm_num [SingularCanard]

-- For `α = F₁₃ = 1` the region `Ω` has the levels of `[-1, 0]`, below the canard.
example : ((0 : ℝ), (1 / 2 : ℝ), (-1 / 2 : ℝ)) ∈ Omega 1 1 ∧
    ((0 : ℝ), (2 : ℝ), (-1 / 2 : ℝ)) ∉ Omega 1 1 ∧ ((0 : ℝ), (0 : ℝ), (-2 : ℝ)) ∉ Omega 1 1 := by
  norm_num [Omega, lamH]

/-! ### Why the threshold takes only the heights next to `0`

With the supremum over all heights whose first arcs are strictly concave, the threshold would be `0`
at every level. The tangency would then be a statement about no arc at all, the threshold wouldn't
decrease, and no periodic orbit would cross the positive `v`-axis there. -/

/-- The supremum over all heights whose first arcs are strictly concave. -/
private noncomputable def supAllHeights (δ α F₁₃ F₁₁₁ lam : ℝ) : ℝ :=
  sSup {v : ℝ | 0 < v ∧ ∀ (U : ℝ) (q : ℝ → ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U → q 0 = v →
      ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0}

private theorem supAllHeights_eq_zero {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) :
    supAllHeights δ α F₁₃ F₁₁₁ lam = 0 := by
  refine Real.sSup_of_not_bddAbove fun hb => (sSup_all_concaveHeights hδ hF α F₁₃ lam).1 ?_
  refine hb.mono ?_
  rintro v ⟨hv, q, U, hq, hq0, hneg⟩
  refine ⟨hv, fun V p hp hp0 => ?_⟩
  obtain ⟨rfl, he⟩ := hp.unique (continuous_iff_continuousAt.2 fun u =>
    (hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam u).continuousAt) hq ⟨le_rfl, hp.turn_pos⟩
    hq.turn_pos (hp0.trans hq0.symm)
  intro u hu
  have h1 : deriv p =ᶠ[nhds u] deriv q := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he (Ioo_subset_Icc_self hy)
  rw [h1.deriv_eq]
  exact hneg u hu

-- No first arc starts there.
example {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) :
    ¬ ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧
      q 0 = supAllHeights δ α F₁₃ F₁₁₁ lam := by
  rintro ⟨q, U, hq, hq0⟩
  have := hq.speed_pos 0 ⟨le_rfl, hq.turn_pos⟩
  rw [hq0, supAllHeights_eq_zero hδ hF] at this
  simp [frozenDrift] at this

-- It doesn't decrease along the levels of `(λ_H(α), 0]`.
example {δ α F₁₃ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (hF₁₃ : 0 < F₁₃) (hα : 0 < α) :
    ¬ StrictAntiOn (supAllHeights δ α F₁₃ F₁₁₁) (Ioc (lamH α F₁₃) 0) := by
  intro h
  have h0 : lamH α F₁₃ < 0 := by rw [lamH_lt_iff hF₁₃]; simpa using hα
  have := h (⟨by linarith, by linarith⟩ : lamH α F₁₃ / 2 ∈ Ioc (lamH α F₁₃) 0) ⟨h0, le_rfl⟩
    (by linarith)
  rw [supAllHeights_eq_zero hδ hF, supAllHeights_eq_zero hδ hF] at this
  exact lt_irrefl _ this

-- No periodic orbit crosses the positive axis there, so no level would be a closing level.
example {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) :
    ¬ IsFrozenCycleCrossing δ α F₁₃ F₁₁₁ lam (supAllHeights δ α F₁₃ F₁₁₁ lam) := by
  rintro ⟨h, -⟩
  rw [supAllHeights_eq_zero hδ hF] at h
  exact lt_irrefl _ h

-- So for this threshold there is no range of unfolding values with closing levels.
example {F₁₃ F₁₁₁ : ℝ} (hF : F₁₁₁ < 0) : ¬ ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ αc αs : ℝ, αc < αs ∧
    ∃ lamC : ℝ → ℝ, ∀ α ∈ Ioc αc αs, IsFrozenCycleCrossing δ α F₁₃ F₁₁₁ (lamC α)
      (supAllHeights δ α F₁₃ F₁₁₁ (lamC α)) := by
  rintro ⟨δ₀, hδ₀, h⟩
  obtain ⟨αc, αs, hlt, lamC, hC⟩ := h (δ₀ / 2) ⟨by linarith, by linarith⟩
  have := (hC αs ⟨hlt, le_rfl⟩).1
  rw [supAllHeights_eq_zero (by linarith) hF] at this
  exact lt_irrefl _ this
