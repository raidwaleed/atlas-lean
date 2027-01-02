/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.AdjointWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing the solution up to the terminal time

Use the same weight and disk in two consecutive comparisons. The intermediate
weighted masses agree by construction, and the final one vanishes.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

local notation "a₀" => FluxLimitedChemotaxis.halfAge
local notation "P₀" => FluxLimitedChemotaxis.mixed
local notation "A₀" => FluxLimitedChemotaxis.ageIntegral

variable {χ v β ε σ θ δ γ η T L κ M : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

/-- A continuous nonnegative initial mobile density satisfying `IsInitialRho1`
has weighted mass at least `M * k` on any concentric closed disk of radius at least `L`,
for any continuous nonnegative weight bounded below by `k ≥ 0` on the initial disk. -/
public lemma IsInitialRho1.weighted (hu : IsInitialRho1 u M L κ) (hc : Continuous (u 0))
    (hp : ∀ x, 0 ≤ u 0 x) {k d : ℝ} (hk : 0 ≤ k) (hL : L ≤ d)
    {W : E → ℝ} (hw : Continuous W) (hn : ∀ x, 0 ≤ W x) (hl : ∀ x, ‖x‖ ≤ L → k ≤ W x) :
    M * k ≤ ∫ x in Metric.closedBall (0 : E) d, u 0 x * W x := by
  let K := Metric.closedBall (0 : E) L
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) hK
  have hm : M ≤ ∫ x in K, u 0 x := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
    exact hu.1.ge
  apply le_trans (mul_le_mul_of_nonneg_right hm hk)
  rw [← integral_mul_const]
  apply le_trans _ (setIntegral_mono_set
    ((hc.mul hw).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun x ↦ mul_nonneg (hp x) (hn x))
    (Eventually.of_forall fun _ hx ↦ Metric.closedBall_subset_closedBall hL hx))
  apply setIntegral_mono_on (hi.mul_const k) ((hc.mul hw).continuousOn.integrableOn_compact hK)
    hK.measurableSet
  intro x hx
  exact mul_le_mul_of_nonneg_left (hl x (by simpa [K] using hx)) (hp x)

private lemma two_pieces {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ T) (I J : ℝ → ℝ)
    (hz : I T = 0) (h : ∀ b d, 0 ≤ b → b ≤ d → d ≤ T → a ∉ Ioo b d →
      IntegrableOn J (Ioc b d) ∧ I b ≤ I d + ∫ t in Ioc b d, J t) :
    IntegrableOn J (Ioc 0 T) ∧ I 0 ≤ ∫ t in Ioc 0 T, J t := by
  obtain ⟨h₁, h₂⟩ := h 0 a le_rfl ha ht (by simp)
  obtain ⟨h₃, h₄⟩ := h a T ha ht le_rfl (by simp)
  have hj : Disjoint (Ioc 0 a) (Ioc a T) := disjoint_left.mpr fun _ hx hy ↦ hy.1.not_ge hx.2
  rw [← Ioc_union_Ioc_eq_Ioc ha ht, setIntegral_union hj measurableSet_Ioc h₁ h₃]
  exact ⟨h₁.union h₃, by linarith⟩

/-- For a solution with the prescribed initial data and limiter, assume positive
`σ, θ, χ, β`, nonnegative `ε,L,T`, speed in `(0,1]`, and `γ = θχ/σ ≥ 512`.
If the stationary mass at `T` is at least `πθ` and `T` covers twice the travel
time from `L` plus eight mixing intervals, then for each positive lower age
at most one mixing interval, the time integral of the spatially integrated
source and reaction costs exists and dominates the initial mobile mass
times half the scaled time. -/
public theorem IsChemotaxisSolution.dual_bound (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hσ : 0 < σ) (hθ : 0 < θ) (hχ : 0 < χ) (hv : 0 < v) (hv' : v ≤ 1)
    (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β) (hf : IsInitialRho2 f θ η)
    (hu : IsInitialRho1 u M L κ) (hL : 0 ≤ L) (hγ : γ = θ * χ / σ) (hg : 512 ≤ γ)
    (ht : 0 ≤ T) (hm : ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (f T x))
    (hl : 2 * (travelTime v γ L + 4 * a₀ v) ≤ T) (hd : 0 < δ) (hd' : δ ≤ a₀ v) :
    let D := Metric.closedBall (0 : E) (testRadius v T)
    let W := weight v γ θ T δ (f T)
    let J := fun t ↦ ∫ x in D, u t x * (P₀ v (f T) δ x + ε * f t x * W t x)
    IntegrableOn J (Ioc 0 T) ∧ M * (transportGain * θ * v ^ 2 * (T / 2)) ≤ ∫ t in Ioc 0 T, J t := by
  intro D W J
  let I (t : ℝ) := ∫ x in D, u t x * W t x
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  have hg' : 0 < γ := by linarith
  have htrav := le_travelTime hv hv' hg' hL
  have hdisk := lt_testRadius v T
  have hmass := h.remaining_mass he hθ.le hf ht hm
  obtain ⟨hb, hsupp⟩ := h.source_bounds he hθ.le hf T ht
  have hc := h.2.2.2.1 T ht
  have hi : M * (transportGain * θ * v ^ 2 * (T / 2)) ≤ I 0 := by
    have := transportGain_mem.1
    apply hu.weighted (h.2.2.1 0 le_rfl).continuous (h.1 0 le_rfl)
      (by positivity) (by linarith) (weight_space hv hd hc _ _ _ _).continuous
    · exact fun x ↦ (weight_bounds hv hv' hg' hθ.le hd hc.continuous hb hsupp
        (left_mem_Icc.mpr ht) x).1
    exact fun _ hx ↦ weight_lower hv hg' hθ.le hd hc.continuous hb hsupp ht hl hx
  have hz : I T = 0 := by simp [I, W, weight_terminal hv hg']
  suffices hJ : IntegrableOn J (Ioc 0 T) ∧ I 0 ≤ ∫ t in Ioc 0 T, J t from
    ⟨hJ.1, hi.trans hJ.2⟩
  apply two_pieces (a := T - a₀ v) (by linarith) (by linarith) I J hz
  intro a b h₀ hab h₁ hj
  have hjoin (s) (hs : s ∈ Ioo a b) : T - s ≠ a₀ v := by
    intro heq
    exact hj ((show s = T - a₀ v by linarith) ▸ hs)
  obtain ⟨N, hn, hw, hgrad⟩ := weight_test hv hv' hg' hθ.le hd hc hb hsupp h₀ h₁ hjoin
  apply h.compare he hθ.le hβ hΨ hf (ht.trans_lt hdisk) h₀ hab (by linarith : 0 ≤ N)
    hw (FluxLimitedChemotaxis.mixed_continuous hv hc hd) _ hgrad
  · intro s hs x _
    have hs' : s ∈ Icc 0 T := ⟨h₀.trans hs.1.le, hs.2.le.trans h₁⟩
    exact weight_drift hv hv' hg hθ.le hd hd' hc hb hsupp (hmass T (right_mem_Icc.mpr ht))
      hs'.2 x _ (hΨ.speed hβ _) (h.inward he hσ hθ hχ hv hβ hΨ hf hγ hs'.1 (hmass s hs'))
  intro x _
  obtain ⟨h₁, h₂⟩ := FluxLimitedChemotaxis.mixed_bounds hv hd hc.continuous hb hsupp x
  exact ⟨h₁, h₂.trans hn⟩

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
