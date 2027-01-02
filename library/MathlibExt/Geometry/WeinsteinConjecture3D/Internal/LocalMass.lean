/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ChartEstimates

import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.TubeVolume
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mass along orbit segments

Let `s` be a function whose derivatives along the Reeb field and a contact frame are at most `G √r`,
and suppose `s ≤ 3/4` along an orbit segment of the Reeb flow. Then the integral of the positive
part of `r (1 - s)` over every neighbourhood of the segment is bounded below, independently of `r`,
once `r` is large.
-/

@[expose] public section

open Bundle Filter Module Set VectorField MeasureTheory
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x}

/- The mass bound at the point `x` with the constant `c`. For every open neighbourhood `U` of the
orbit segment of length `τ` that starts at `x` there are a neighbourhood of `x` and an `r₀` such
that the following holds for `r ≥ r₀`. If a smooth function `s` satisfies `FrameGradientBound` with
the bound `G √r`, and `s ≤ 3 / 4` along the orbit segment of length `τ` that starts at some point of
this neighbourhood, then the integral over `U` of the positive part of `r (1 - s)` is at least
`c`. -/
def MassBoundAt (𝓕 : ContactFrameAtlas lam dlam) (vol : Measure M)
    (hR1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, R x⟩ : TangentBundle I M))) (τ G : ℝ)
    (c : ENNReal) (x : M) : Prop :=
  ∀ U : Set M, IsOpen U → (∀ t ∈ Icc 0 τ, compactFlow R hR1 t x ∈ U) →
    ∃ V ∈ 𝓝 x, ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ s : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ s →
      FrameGradientBound 𝓕 R s (G * √r) → ∀ z ∈ V,
        (∀ t ∈ Icc 0 τ, s (compactFlow R hR1 t z) ≤ 3 / 4) →
          c ≤ ∫⁻ x in U, ENNReal.ofReal (r * (1 - s x)) ∂vol

private theorem exists_local_mass (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam R)
    (hRs : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (hR1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (𝓕 : ContactFrameAtlas lam dlam) {vol : Measure M} (hvol : HasPositiveDensity I vol)
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 < G) (x₀ : M) :
    ∃ c₀ : ENNReal, c₀ ≠ 0 ∧ ∃ N₀ ∈ 𝓝 x₀, ∀ x ∈ N₀, MassBoundAt 𝓕 vol hR1 τ G c₀ x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨C, hC, N₁, hN₁, hN₁s, hgrad⟩ := exists_chart_gradient_bound hE hc hR 𝓕 x₀
  obtain ⟨ℓ, N₂, hN₂, hN₂s, hℓ⟩ := exists_chart_functional hRs hR x₀
  obtain ⟨ν, hν, U₀, hU₀, hU₀s, hdens⟩ := hvol x₀
  set ψ := extChartAt I x₀ with hψ
  set y₀ := ψ x₀ with hy₀
  set φ := compactFlow R hR1 with hφ
  have hsymm : ψ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have hN : N₁ ∩ N₂ ∩ U₀ ∈ 𝓝 (ψ.symm y₀) := by
    rw [hsymm]; exact inter_mem (inter_mem hN₁ hN₂) hU₀
  have htn : ψ.target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem htn
    ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds hN))
  -- a uniform time and a neighbourhood on which the flow stays in the small ball
  have hP : ψ.source ∩ ψ ⁻¹' Metric.ball y₀ δ ∈ 𝓝 x₀ :=
    inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
  have hF : Continuous fun q : ℝ × M ↦ φ q.1 q.2 := φ.cont'
  have hP' : (fun q : ℝ × M ↦ φ q.1 q.2) ⁻¹' (ψ.source ∩ ψ ⁻¹' Metric.ball y₀ δ) ∈
      𝓝 ((0 : ℝ), x₀) := by
    refine hF.continuousAt.preimage_mem_nhds ?_
    simpa [φ.map_zero_apply] using hP
  obtain ⟨u₁, hu₁, N₀, hN₀, hprod⟩ := mem_nhds_prod_iff.1 hP'
  obtain ⟨ε₁, hε₁, hε₁u⟩ := Metric.mem_nhds_iff.1 hu₁
  set τ₀ := min τ (ε₁ / 2) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hτ (by linarith)
  have hτ₀τ : τ₀ ≤ τ := min_le_left _ _
  have hstay : ∀ x ∈ N₀, ∀ t ∈ Icc 0 τ₀, φ t x ∈ ψ.source ∧ ψ (φ t x) ∈ Metric.ball y₀ δ := by
    intro x hx t ht
    refine hprod (⟨hε₁u ?_, hx⟩ : ((t, x) : ℝ × M) ∈ u₁ ×ˢ N₀)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_right τ (ε₁ / 2)]
  set L := ‖ℓ‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨ENNReal.ofReal (τ₀ / (2 * L) / (512 * (C * G) ^ 2)) * ν (Metric.ball 0 1), ?_,
    N₀, hN₀, ?_⟩
  · refine mul_ne_zero ?_ (Metric.measure_ball_pos ν 0 one_pos).ne'
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  intro x hx U hU hxU
  have hCG : 0 < C * G := mul_pos hC hG
  -- the orbit segment in the chart
  have hγc : ∀ z, Continuous fun t : ℝ ↦ φ t z := fun z ↦
    hF.comp (continuous_id.prodMk continuous_const)
  set K := (fun t ↦ ψ (φ t x)) '' Icc 0 τ₀ with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((continuousOn_extChartAt x₀).comp (hγc x).continuousOn fun t ht ↦ (hstay x hx t ht).1)
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU
  have hKO : K ⊆ (ψ.target ∩ ψ.symm ⁻¹' U) ∩ Metric.ball y₀ δ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := hstay x hx t ht
    refine ⟨⟨ψ.map_source h1, ?_⟩, h2⟩
    change ψ.symm (ψ (φ t x)) ∈ U
    rw [ψ.left_inv h1]
    exact hxU t ⟨ht.1, ht.2.trans hτ₀τ⟩
  obtain ⟨ε, hε, hεK⟩ := hKc.exists_thickening_subset_open (hO.inter Metric.isOpen_ball) hKO
  -- nearby orbit segments stay close
  have hV : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc 0 τ₀, φ t z ∈ ψ.source ∧
      dist (ψ (φ t z)) (ψ (φ t x)) < ε / 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have h1 : φ t x ∈ ψ.source := (hstay x hx t ht).1
    have hc1 : ContinuousAt (fun q : M × ℝ ↦ φ q.2 q.1) (x, t) :=
      (hF.comp (continuous_snd.prodMk continuous_fst)).continuousAt
    have hc2 : ContinuousAt (fun q : M × ℝ ↦ φ q.2 x) (x, t) :=
      ((hγc x).comp continuous_snd).continuousAt
    have hψc : ContinuousAt ψ (φ t x) := continuousAt_extChartAt' h1
    have hd : ContinuousAt (fun q : M × ℝ ↦ dist (ψ (φ q.2 q.1)) (ψ (φ q.2 x))) (x, t) :=
      (ContinuousAt.comp (x := (x, t)) (f := fun q : M × ℝ ↦ φ q.2 q.1) hψc hc1).dist
        (ContinuousAt.comp (x := (x, t)) (f := fun q : M × ℝ ↦ φ q.2 x) hψc hc2)
    refine (hc1.eventually ((isOpen_extChartAt_source x₀).mem_nhds h1)).and ?_
    refine hd.eventually_lt continuousAt_const ?_
    simpa using half_pos hε
  refine ⟨_, hV, max 1 ((1 / (4 * (C * G) * ε)) ^ 2 + 1), fun r hr s hs hsκ z hz hz34 ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hsq : 0 < √r := Real.sqrt_pos.2 hr0
  have hsqr : √r * √r = r := Real.mul_self_sqrt hr0.le
  set ρ := 1 / (8 * (C * G) * √r) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ < ε / 2 := by
    have h1 : 1 / (4 * (C * G) * ε) < √r := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith [(le_max_right 1 ((1 / (4 * (C * G) * ε)) ^ 2 + 1)).trans hr]
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [hρ, div_lt_iff₀ (by positivity)]
    linarith
  set η : ℝ → E := fun t ↦ ψ (φ t z) with hη
  have hηB : ∀ t ∈ Icc 0 τ₀, ∀ y ∈ Metric.ball (η t) ρ,
      y ∈ (ψ.target ∩ ψ.symm ⁻¹' U) ∩ Metric.ball y₀ δ := by
    intro t ht y hy
    refine hεK (Metric.mem_thickening_iff.2 ⟨ψ (φ t x), ⟨t, ht, rfl⟩, ?_⟩)
    have h1 : dist y (η t) < ρ := hy
    have h2 := (hz t ht).2
    have h3 := dist_triangle y (η t) (ψ (φ t x))
    linarith
  have hηB' : ∀ t ∈ Icc 0 τ₀, η t ∈ Metric.ball y₀ δ := fun t ht ↦
    (hηB t ht _ (Metric.mem_ball_self hρ0)).2
  have hηs : ∀ t ∈ Icc 0 τ₀, ψ.symm (η t) = φ t z := fun t ht ↦ ψ.left_inv (hz t ht).1
  -- the function is at most `7/8` on the tube
  have hdiff : ∀ y ∈ Metric.ball y₀ δ, DifferentiableAt ℝ (s ∘ ψ.symm) y := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (s ∘ ψ.symm) y :=
      (hs _).comp y ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hball hy).1))
    exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  have hbd : ∀ y ∈ Metric.ball y₀ δ, ‖fderiv ℝ (s ∘ ψ.symm) y‖ ≤ C * (G * √r) := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Real.norm_eq_abs]
    exact hgrad s hs _ hsκ y (hball hy).1 (hball hy).2.1.1 v
  have h78 : ∀ t ∈ Icc 0 τ₀, ∀ y ∈ Metric.ball (η t) ρ, s (ψ.symm y) ≤ 7 / 8 := by
    intro t ht y hy
    have h1 := (convex_ball y₀ δ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd (hηB' t ht)
      (hηB t ht y hy).2
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖y - η t‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hy).le
    have h3 : C * (G * √r) * ‖y - η t‖ ≤ 1 / 8 := by
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      rw [hρ]
      field_simp
    have h4 := (abs_le.1 (h1.trans h3)).2
    have h5 := hz34 t ⟨ht.1, ht.2.trans hτ₀τ⟩
    simp only [Function.comp_apply] at h4
    rw [hηs t ht] at h4
    linarith
  -- the tube has large volume
  have hadv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ τ₀ → b - a ≤ ℓ (η b) - ℓ (η a) := by
    intro a b ha hab hb
    have hder : ∀ t ∈ Icc 0 τ₀, ∃ w : E, HasDerivAt η w t ∧ 1 ≤ ℓ w := by
      intro t ht
      refine hℓ (fun t ↦ φ t z) (isMIntegralCurve_compactFlow hR1 z) t ?_
      have := (hball (hηB' t ht)).2.1.2
      rwa [hηs t ht] at this
    have hder' : ∀ t ∈ Icc 0 τ₀, ∃ w : ℝ, HasDerivAt (fun t ↦ ℓ (η t)) w t ∧ 1 ≤ w := by
      intro t ht
      obtain ⟨w, hw, hw1⟩ := hder t ht
      exact ⟨ℓ w, ℓ.hasFDerivAt.comp_hasDerivAt t hw, hw1⟩
    have h := (convex_Icc 0 τ₀).mul_sub_le_image_sub_of_le_deriv (f := fun t ↦ ℓ (η t)) (C := 1)
      (fun t ht ↦ (hder' t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hder' t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hder' t (interior_subset ht)).choose_spec.1.deriv]
        exact (hder' t (interior_subset ht)).choose_spec.2) a ⟨ha, hab.trans hb⟩ b
        ⟨ha.trans hab, hb⟩ hab
    linarith
  have hvolT := tube_volume_ge hE ν ℓ hL0 (by linarith : ‖ℓ‖ ≤ L) hτ₀0 hρ0 η hadv
  set T := ⋃ t ∈ Icc 0 τ₀, Metric.ball (η t) ρ with hT
  have hTo : IsOpen T := isOpen_biUnion fun t _ ↦ Metric.isOpen_ball
  have hTmem : ∀ y ∈ T, ∃ t ∈ Icc 0 τ₀, y ∈ Metric.ball (η t) ρ := by
    intro y hy
    simpa [hT] using hy
  set A := ψ.source ∩ ψ ⁻¹' T with hA
  have hAo : IsOpen A :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hTo
  have hAU : A ⊆ U := by
    intro x' hx'
    obtain ⟨t, ht, hy⟩ := hTmem _ hx'.2
    have := (hηB t ht _ hy).1.2
    change ψ.symm (ψ x') ∈ U at this
    rwa [ψ.left_inv hx'.1] at this
  have hAs : ∀ x' ∈ A, ENNReal.ofReal (r / 8) ≤ ENNReal.ofReal (r * (1 - s x')) := by
    intro x' hx'
    obtain ⟨t, ht, hy⟩ := hTmem _ hx'.2
    have := h78 t ht _ hy
    rw [ψ.left_inv hx'.1] at this
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hvolA : ν T ≤ vol A := by
    have h1 : T ⊆ T ∩ ψ '' U₀ := by
      intro y hy
      obtain ⟨t, ht, hyt⟩ := hTmem y hy
      have h2 := hball (hηB t ht y hyt).2
      exact ⟨hy, ψ.symm y, h2.2.2, ψ.right_inv h2.1⟩
    refine (measure_mono h1).trans ((hdens T hTo).trans (measure_mono ?_))
    exact inter_subset_inter_left _ hU₀s
  calc ENNReal.ofReal (τ₀ / (2 * L) / (512 * (C * G) ^ 2)) * ν (Metric.ball 0 1)
      = ENNReal.ofReal (r / 8) *
          (ENNReal.ofReal (τ₀ / (2 * L) * ρ ^ 2) * ν (Metric.ball 0 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h1 : ρ ^ 2 = 1 / (64 * (C * G) ^ 2 * r) := by
          rw [hρ, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hr0.le]
          norm_num
        rw [h1]
        field_simp
        norm_num
    _ ≤ ENNReal.ofReal (r / 8) * vol A := by gcongr; exact hvolT.trans hvolA
    _ = ∫⁻ _ in A, ENNReal.ofReal (r / 8) ∂vol := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (r * (1 - s x)) ∂vol :=
        setLIntegral_mono' hAo.measurableSet hAs
    _ ≤ ∫⁻ x in U, ENNReal.ofReal (r * (1 - s x)) ∂vol := lintegral_mono_set hAU

/- **Uniform mass bound.** On a closed contact three-manifold with a measure of positive density,
the mass bound holds at every point with one constant `c ≠ 0`. -/
theorem exists_uniform_mass (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam R)
    (hRs : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (hR1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (𝓕 : ContactFrameAtlas lam dlam) {vol : Measure M} (hvol : HasPositiveDensity I vol)
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 < G) :
    ∃ c : ENNReal, c ≠ 0 ∧ ∀ x, MassBoundAt 𝓕 vol hR1 τ G c x := by
  have key : ∃ c : ENNReal, c ≠ 0 ∧ ∀ x ∈ (univ : Set M), MassBoundAt 𝓕 vol hR1 τ G c x := by
    refine isCompact_univ.induction_on (p := fun S ↦ ∃ c : ENNReal, c ≠ 0 ∧
      ∀ x ∈ S, MassBoundAt 𝓕 vol hR1 τ G c x) ⟨1, one_ne_zero, fun x hx ↦ hx.elim⟩ ?_ ?_ ?_
    · rintro S T hST ⟨c, hc0, h⟩
      exact ⟨c, hc0, fun x hx ↦ h x (hST hx)⟩
    · rintro S T ⟨c, hc0, h⟩ ⟨c', hc0', h'⟩
      have hmono : ∀ {c₁ c₂ : ENNReal} {x : M}, c₁ ≤ c₂ → MassBoundAt 𝓕 vol hR1 τ G c₂ x →
          MassBoundAt 𝓕 vol hR1 τ G c₁ x := by
        intro c₁ c₂ x hle hm U hU hxU
        obtain ⟨V, hV, r₀, hr₀⟩ := hm U hU hxU
        exact ⟨V, hV, r₀, fun r hr s hs hsκ z hz hz34 ↦
          hle.trans (hr₀ r hr s hs hsκ z hz hz34)⟩
      refine ⟨min c c', ?_, fun x hx ↦ ?_⟩
      · rcases min_choice c c' with h1 | h1 <;> rw [h1] <;> assumption
      · rcases hx with hx | hx
        · exact hmono (min_le_left _ _) (h x hx)
        · exact hmono (min_le_right _ _) (h' x hx)
    · intro x₀ _
      obtain ⟨c₀, hc₀, N₀, hN₀, h⟩ := exists_local_mass hE hc hR hRs hR1 𝓕 hvol hτ hG x₀
      exact ⟨N₀, mem_nhdsWithin_of_mem_nhds hN₀, c₀, hc₀, h⟩
  obtain ⟨c, hc0, h⟩ := key
  exact ⟨c, hc0, fun x ↦ h x (mem_univ x)⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
