/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.Model
public import Domains.Biology.FluxLimitedChemotaxisHalftime.NewtonianField
public import Domains.Biology.FluxLimitedChemotaxisHalftime.LocalMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coefficient bounds from the chemotaxis equations

For nonnegative reaction rate and the prescribed stationary initial data,
the stationary density stays nonnegative, is pointwise nonincreasing,
and vanishes outside the closed unit disk. Its potential therefore satisfies
the uniform gradient and Laplacian bounds.
Together with the planar energy estimate these give the
coefficient bounds needed for comparison on each fixed disk.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {χ v β ε σ θ δ : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

/-- A flux limiter gives a continuously differentiable velocity on the entire
plane, including at zero because the limiter is linear near zero. -/
public lemma IsFluxLimiter.velocity_smooth (h : IsFluxLimiter Ψ χ v β) :
    ContDiff ℝ 1 (chemotaxisVelocity Ψ) := by
  obtain ⟨hΨ, _, _, _, ⟨δ, _, hd, he, _⟩, _⟩ := h
  apply contDiff_iff_contDiffAt.mpr
  intro g
  by_cases hg : g = 0
  · subst g
    have hc : ContDiffAt ℝ 1 (fun y : E ↦ χ • y) 0 := (contDiff_const (c := χ)).smul
      contDiff_id |>.contDiffAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E) (sub_pos.mpr hd)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    unfold chemotaxisVelocity ShearFlowSearch.chemotaxisVelocity
    split_ifs with h0
    · simp [norm_eq_zero.mp h0]
    · rw [he _ (norm_nonneg _) hy.le, mul_div_cancel_right₀ _ h0]
  have hp := norm_pos_iff.mpr hg
  have hn : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) g := contDiffAt_id.norm ℝ hg
  have hh := (hΨ.contDiffAt (Ici_mem_nhds hp)).of_le (m := 1) (by simp)
  have hc := (((hh.comp g hn).div hn hp.ne').smul contDiffAt_id)
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact ite_eq_right (ne_of_gt hy)

/-- At nonnegative inputs the limiter lies between the clipped linear law
and the saturation level, for positive saturation threshold. -/
public lemma IsFluxLimiter.bounds (h : IsFluxLimiter Ψ χ v β) (hβ : 0 < β)
    {z : ℝ} (hz : 0 ≤ z) : min (χ * z) v ≤ Ψ z ∧ Ψ z ≤ v := by
  obtain ⟨_, hm, _, _, ⟨δ, _, _, he, hb⟩, hs, _⟩ := h
  rcases le_or_gt β z with h | h
  · rw [hs z h]
    exact ⟨min_le_right _ _, le_rfl⟩
  refine ⟨?_, (hm hz hβ.le h.le).trans (hs β le_rfl).le⟩
  apply (min_le_left _ _).trans
  rcases le_or_gt z (β - δ) with hl | hl
  · exact (he _ hz hl).ge
  exact hb z hl h

/-- The speed for a flux limiter with positive threshold is at most its saturation
level everywhere on the plane. -/
public lemma IsFluxLimiter.speed (h : IsFluxLimiter Ψ χ v β) (hβ : 0 < β) (g : E) :
    ‖chemotaxisVelocity Ψ g‖ ≤ v := by
  have hn := h.2.2.2.1 _ (norm_nonneg g)
  have hi := (h.bounds hβ (norm_nonneg g)).2
  unfold chemotaxisVelocity ShearFlowSearch.chemotaxisVelocity
  split_ifs with h0
  · rw [norm_zero]
    exact hn.trans hi
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hn (norm_nonneg _)), div_mul_cancel₀ _ h0]
  exact hi

/-- The stationary density is nonincreasing on `[0,∞)` at each spatial point
for a solution with nonnegative reaction rate. -/
public lemma IsChemotaxisSolution.antitone (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (x : E) : AntitoneOn (fun t ↦ f t x) (Ici 0) := by
  obtain ⟨hu, hf, _, _, _, _, hd, _, eq, _⟩ := h
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ -ε * u s x * f s x)
    (convex_Ici _) (fun s hs ↦ (hd s hs x).continuousWithinAt)
  · intro s hs
    rw [← eq s (interior_subset hs) x]
    exact (hd s (interior_subset hs) x).hasDerivWithinAt.mono interior_subset
  intro s hs
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (hu s (interior_subset hs) x))
    (hf s (interior_subset hs) x)

/-- For a solution with nonnegative `ε, θ` and the prescribed stationary initial
data, at every nonnegative time the stationary density is between zero and
`2θ` and vanishes outside the closed unit disk. -/
public lemma IsChemotaxisSolution.source_bounds (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hf : IsInitialRho2 f θ δ) (s : ℝ) (hs : 0 ≤ s) :
    (∀ x, f s x ∈ Icc (0 : ℝ) (2 * θ)) ∧
    (∀ x ∉ Metric.closedBall (0 : E) 1, f s x = 0) := by
  have hu (x) := (h.antitone he x (mem_Ici.mpr le_rfl) hs hs).trans (hf.2.2.1 x).2
  constructor
  · intro x
    refine ⟨h.2.1 s hs x, (hu x).trans ?_⟩
    by_cases hx : x ∈ Metric.ball (0 : E) 1
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    positivity
  intro x hx
  have hn : x ∉ Metric.ball (0 : E) 1 := fun hx' ↦ hx (Metric.ball_subset_closedBall hx')
  exact le_antisymm ((hu x).trans (indicator_of_notMem hn _).le) (h.2.1 s hs x)

/-- Spatial integrability of the stationary density at any nonnegative time
under the solution and initial stationary density conditions, for nonnegative
reaction rate and nonnegative `θ`. -/
public lemma IsChemotaxisSolution.source_integrable (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hf : IsInitialRho2 f θ δ) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (f s) :=
  (h.2.2.2.1 s hs).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall _ _) (h.source_bounds he hθ hf s hs).2)

/-- If the nonnegative mass integral at time `T ≥ 0` is at least `πθ`, so is
the ordinary mass at all times in `[0,T]`, for a solution with the stated initial
stationary density, nonnegative reaction rate and nonnegative `θ`. -/
public lemma IsChemotaxisSolution.remaining_mass (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hf : IsInitialRho2 f θ δ) {T : ℝ} (ht : 0 ≤ T)
    (hm : ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (f T x))
    (s : ℝ) (hs : s ∈ Icc 0 T) : Real.pi * θ ≤ ∫ x, f s x := by
  have hi := h.source_integrable he hθ hf T ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (h.2.1 T ht)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg (h.2.1 T ht))] at hm
  exact hm.trans (integral_mono hi (h.source_integrable he hθ hf s hs.1)
    fun x ↦ h.antitone he x hs.1 ht hs.2)

/-- The uniform coefficient and profile bounds on an arbitrary closed disk of
positive radius follow from the limiter, solution and stationary initial data,
with positive threshold and nonnegative reaction rate and `θ`. The common
bound is at least `ε * (2 * θ)` and the evolution satisfies the density
equation on any time piece starting at `a ≥ 0`. -/
public theorem IsChemotaxisSolution.on_disk (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β)
    (hf : IsInitialRho2 f θ δ) {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ε * (2 * θ) ≤ L ∧
      FluxLimitedChemotaxis.Profile (Metric.closedBall 0 d) L (FluxLimitedChemotaxis.diskWeight d) ∧
      FluxLimitedChemotaxis.Evolution (Metric.closedBall 0 d) a b L u
        (fun t x ↦ chemotaxisVelocity Ψ (gradient (c t) x)) (fun t x ↦ ε * f t x) := by
  let D := Metric.closedBall (0 : E) d
  have hD : IsCompact D := isCompact_closedBall _ _
  have hp : 0 < volume.real D := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ hd).ne' hD.measure_lt_top.ne
  obtain ⟨R, hR⟩ := FluxLimitedChemotaxis.newtonian_bounds
    (show 0 ≤ 2 * θ by positivity) (1 / (2 * Real.pi * σ))
  obtain ⟨B, hB⟩ := FluxLimitedChemotaxis.velocity_trace_bound hd R hΨ.velocity_smooth
  obtain ⟨L, hL, hsize, hw⟩ := FluxLimitedChemotaxis.exists_profile hD
    (FluxLimitedChemotaxis.diskWeight_smooth d) (FluxLimitedChemotaxis.diskWeight_nonneg d)
    (max (ε * (2 * θ)) (max v (B / volume.real D)))
  rw [max_le_iff, max_le_iff] at hsize
  have hb := h.source_bounds he hθ hf
  obtain ⟨hu, _, hcu, hcf, hcc, hdu, _, eq, _, grad⟩ := h
  refine ⟨L, hL, hsize.1, hw, ?_, fun t ht ↦ hcu t (ha.trans ht.1),
    fun t ht ↦ hu t (ha.trans ht.1), ?_, ?_⟩
  · intro x
    exact (show ContinuousOn (fun t ↦ u t x) (Ici 0) from
      fun t ht ↦ (hdu t ht x).continuousWithinAt).mono
        (fun _ ht ↦ ha.trans ht.1)
  · intro t ht
    have ht' := ha.trans ht.1.le
    obtain ⟨h₀, hs⟩ := hb t ht'
    obtain ⟨hg, h₁, h₂⟩ := hR (f t) (c t) (hcf t ht') (hcc t ht') h₀ hs (grad t ht')
    refine ⟨hΨ.velocity_smooth.comp (FluxLimitedChemotaxis.plane_gradient (hcc t ht')),
      continuous_const.mul (hcf t ht').continuous,
      fun x _ ↦ (hΨ.speed hβ _).trans hsize.2.1, ?_, ?_⟩
    · intro x _
      have hi := h₀ x
      rw [abs_of_nonneg (mul_nonneg he hi.1)]
      exact (mul_le_mul_of_nonneg_left hi.2 he).trans hsize.1
    exact (hB (c t) (hcc t ht') hg h₁ h₂).trans
      ((div_le_iff₀ hp).mp hsize.2.2 |>.trans (mul_comm _ _).le)
  intro t ht x
  have ht' := ha.trans ht.1.le
  have hd' := (hdu t ht' x).hasDerivWithinAt.mono (show Ioi t ⊆ Ici 0 from fun _ hs ↦
    ht'.trans (mem_Ioi.mp hs).le)
  convert hd' using 1
  unfold FluxLimitedChemotaxis.densityRate
  rw [FluxLimitedChemotaxis.plane_divergence]
  have h := eq t ht' x
  unfold divergence2 at h
  linarith only [h]

/-- For a flux-limited solution with the stationary initial data, positive
threshold and nonnegative `ε, θ`, the mobile density has uniformly bounded mass
on any fixed closed disk of positive radius over any time piece starting at
`a ≥ 0`. No bound on the initial mass is needed here. -/
public theorem IsChemotaxisSolution.local_mass (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β)
    (hf : IsInitialRho2 f θ δ) {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (b : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc a b, (∫ x in Metric.closedBall (0 : E) d, u s x) ≤ B := by
  have hp : 0 < d + 1 := by positivity
  obtain ⟨_, _, _, _, hu⟩ := h.on_disk he hθ hβ hΨ hf hp ha b
  exact FluxLimitedChemotaxis.local_mass_bound hp (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by linarith)) hu

/-- The adjoint comparison on a single nonnegative time piece for a flux-limited
solution with stationary initial data. The threshold and disk radius are positive,
`ε, θ, M` are nonnegative. The weight satisfies the disk test conditions with
bound `M`, including the lower derivative bound. The source is continuous and
lies in `[0,M]` on the disk. At interior times on the disk the spatial gradient
norm is at most `M` and the adjoint expression is at least the negative source.
Then the integrated source and reaction costs are time integrable and bound the
drop of weighted mass between endpoints. -/
public theorem IsChemotaxisSolution.compare (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β)
    (hf : IsInitialRho2 f θ δ) {d a b M : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b)
    (hM : 0 ≤ M) {W m : ℝ → E → ℝ} {F : E → ℝ}
    (hW : FluxLimitedChemotaxis.TestWeight (Metric.closedBall 0 d) a b M
      (FluxLimitedChemotaxis.diskWeight d) W m)
    (hc : Continuous F) (hF : ∀ x ∈ Metric.closedBall (0 : E) d, F x ∈ Icc (0 : ℝ) M)
    (hg : ∀ s ∈ Ioo a b, ∀ x ∈ Metric.closedBall (0 : E) d, ‖gradient (W s) x‖ ≤ M)
    (hadj : ∀ s ∈ Ioo a b, ∀ x ∈ Metric.closedBall (0 : E) d, -F x ≤
      m s x + Δ (W s) x + inner ℝ (gradient (W s) x) (chemotaxisVelocity Ψ (gradient (c s) x))) :
    let D := Metric.closedBall (0 : E) d
    IntegrableOn (fun t ↦ ∫ x in D, u t x * (F x + ε * f t x * W t x)) (Ioc a b) ∧
    (∫ x in D, u a x * W a x) ≤ (∫ x in D, u b x * W b x) +
      ∫ t in Ioc a b, ∫ x in D, u t x * (F x + ε * f t x * W t x) := by
  intro D
  have hD : IsCompact D := isCompact_closedBall _ _
  have hvol : 0 < volume.real D := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ hd).ne' hD.measure_lt_top.ne
  obtain ⟨L, hL, hq, hp, hu⟩ := h.on_disk he hθ hβ hΨ hf hd ha b
  obtain ⟨B, hm⟩ := h.local_mass he hθ hβ hΨ hf hd ha b
  apply FluxLimitedChemotaxis.adjoint_comparison (m := m) hD hvol hab hL hM hp
    (FluxLimitedChemotaxis.diskWeight_support hd.le) hu _
    (fun t ht ↦ hm t (Ioc_subset_Icc_self ht))
  refine ⟨hW, hc, hF, ?_, fun s hs ↦ continuous_const.mul
    (h.2.2.2.1 s (ha.trans hs.1)).continuous, ?_, hg, hadj⟩
  · intro x
    exact continuousOn_const.mul (fun t ht ↦
      ((h.2.2.2.2.2.2.1 t (ha.trans ht.1) x).continuousWithinAt).mono
        (fun _ hs ↦ ha.trans hs.1))
  intro t ht x _
  obtain ⟨h₀, h₁⟩ := (h.source_bounds he hθ hf t (ha.trans ht.1)).1 x
  exact ⟨mul_nonneg he h₀, (mul_le_mul_of_nonneg_left h₁ he).trans hq⟩

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
