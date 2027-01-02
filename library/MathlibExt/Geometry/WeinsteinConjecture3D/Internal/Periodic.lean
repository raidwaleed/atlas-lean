/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebFlow
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ToGlobal

import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.Concentration
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.LocalMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Seiberg-Witten solutions of bounded energy force a periodic Reeb orbit

A sequence of solutions of the Seiberg-Witten equations with parameter tending to infinity, energy
bounded and first component not uniformly close to norm one gives a periodic orbit of the Reeb
flow.
-/

@[expose] public section

open Bundle Filter Module Set VectorField MeasureTheory
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace GlobalSystem

variable {r B : ℝ}

/- The function `|u|²` of a global system. -/
private noncomputable def sq (S : GlobalSystem I M r B) (x : M) : ℝ :=
  ‖(S.u (S.cover x).choose).1 x‖ ^ 2

private theorem sq_eq (S : GlobalSystem I M r B) (p : S.κ) {x : M} (hx : x ∈ S.V p) :
    S.sq x = ‖(S.u p).1 x‖ ^ 2 := by
  rw [sq, S.norm_u _ p x ⟨(S.cover x).choose_spec, hx⟩]

private theorem sq_eventuallyEq (S : GlobalSystem I M r B) (p : S.κ) {x : M} (hx : x ∈ S.V p) :
    S.sq =ᶠ[𝓝 x] fun y ↦ ((Nm (S.u p)).1 y).re :=
  eventually_of_mem ((S.sys p).isOpen.mem_nhds hx) fun y hy ↦ by
    rw [S.sq_eq p hy]
    exact (re_Nm (S.u p) y).symm

private theorem contMDiff_sq (S : GlobalSystem I M r B) : ContMDiff I 𝓘(ℝ, ℝ) ∞ S.sq := by
  intro x
  obtain ⟨p, hp⟩ := S.cover x
  exact ((contMDiff_re (Nm (S.u p))) x).congr_of_eventuallyEq (S.sq_eventuallyEq p hp)

private theorem along_sq (S : GlobalSystem I M r B)
    (Y : SmoothVectorField I (M := M)) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : along Y S.sq x = ((der Y (Nm (S.u p))).1 x).re := by
  rw [along_congr_of_eventuallyEq (S.sq_eventuallyEq p hx)]
  exact (congrFun (re_der_eq_along Y (Nm (S.u p))) x).symm

variable [CompleteSpace E] [I.Boundaryless] [CompactSpace M]

/- The derivatives of `|u|²` along the three fields are `O(√r)`. -/
private theorem abs_along_sq_le
    (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) (j : Fin 3)
    {x : M} (hx : x ∈ S.V p) : |along (S.X p j) S.sq x| ≤ 4 * √(cG B) * √r := by
  have hB := (S.sys p).one_le
  have hr0 : 0 < r := by nlinarith
  rw [S.along_sq _ p hx]
  refine (Complex.abs_re_le_norm _).trans ((norm_der_Nm_le (S.sys p).real j (S.u p) x).trans ?_)
  have h1 := (S.norm_le_two (by nlinarith) p hx).1
  have h2 : n1 (S.X p) (S.A p) (S.u p) x ≤ √(cG B) * √r := by
    rw [← Real.sqrt_mul (by linarith [one_le_cG hB])]
    refine Real.le_sqrt_of_sq_le ?_
    linarith [S.n1_sq_add_le hr p hx, sq_nonneg (n1 (S.X p) (S.A' p) (S.w p) x)]
  have h3 := n1_nonneg (X := S.X p) (A := S.A p) (S.u p) x
  have h4 := norm_nonneg ((S.u p).1 x)
  nlinarith

/- The derivative of `|u|²` along the first field `X p 0` of the system, the Reeb field in the
application, is bounded independently of `r`. -/
private theorem abs_along_zero_sq_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ)
    {x : M} (hx : x ∈ S.V p) : |along (S.X p 0) S.sq x| ≤ 4 * cR B := by
  have hB := (S.sys p).one_le
  rw [S.along_sq _ p hx, re_der_Nm (S.sys p).real, abs_mul, abs_two]
  have h1 := (S.norm_le_two (by nlinarith) p hx).1
  have h2 := S.norm_Pd_zero_u_le hr p hx
  have h3 := Complex.abs_re_le_norm
    ((starRingEnd ℂ) ((S.u p).1 x) * (Pd (S.X p) (S.A p) 0 (S.u p)).1 x)
  rw [norm_mul, Complex.norm_conj] at h3
  have h4 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  linarith

end GlobalSystem

open GlobalSystem

omit [IsManifold I ∞ M] in
/- The derivative of a smooth function along an integral curve. -/
private theorem hasDerivAt_comp_integralCurve {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ s)
    {R : ∀ x : M, TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ R) (t : ℝ) :
    HasDerivAt (fun t ↦ s (γ t)) (along R s (γ t)) t := by
  have h1 := (((hs (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt).comp t (hγ t)
  set L : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) s (γ t)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (R (γ t))) with hL
  have h4 : HasFDerivAt (s ∘ γ) L t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h6 : L 1 = along R s (γ t) :=
    congrArg (mfderiv I 𝓘(ℝ, ℝ) s (γ t)) (one_smul ℝ (R (γ t)))
  rw [← h6]
  exact h4.hasDerivAt

/- A sequence of solutions of the Seiberg-Witten equations with parameter `r n → ∞` whose
lower-order coefficients `k n` may vary with `n` but obey one bound `B`, with `r n ∫ (1 - |u|²)⁺`
bounded for a finite measure of positive density, and such that, for one `δ > 0`, each solution has
a point where `|u|² ≤ 1 - δ`. -/
def HasUniformEnergySolutions [FiniteDimensional ℝ E] {lam : OneForm I (M := M)}
    {dlam : TwoForm I (M := M)} (Rs : SmoothVectorField I (M := M))
    (𝓕 : ContactFrameAtlas lam dlam) : Prop :=
  letI : MeasurableSpace M := borel M
  ∃ (k : ℕ → 𝓕.ι → SWCoefficients I M) (B : ℝ) (vol : Measure M) (_ : IsFiniteMeasure vol)
    (r : ℕ → ℝ) (σ : ∀ n, SWSolution Rs 𝓕 (k n) (r n)) (C : ENNReal) (δ : ℝ),
    1 ≤ B ∧ (∀ n i, CoefBounds (fX 𝓕 Rs i) (fC 𝓕 Rs i) (Sm.ofMap (k n i).c₁)
      (Sm.ofMap (k n i).c₂) (Sm.ofRealMap (k n i).h₁₂) (Sm.ofRealMap (k n i).h₀₁)
      (Sm.ofRealMap (k n i).h₀₂) (fK 𝓕 Rs i) B) ∧
    HasPositiveDensity I vol ∧ C ≠ ⊤ ∧ 0 < δ ∧ Tendsto r atTop atTop ∧
    (∀ n, ∃ f : M → ℝ, (∀ p, ∀ x ∈ (σ n).V p, f x = r n * (1 - ‖(σ n).u p x‖ ^ 2)) ∧
      ∫⁻ x, ENNReal.ofReal (f x) ∂vol ≤ C) ∧
    ∀ n, ∃ p, ∃ x ∈ (σ n).V p, ‖(σ n).u p x‖ ^ 2 ≤ 1 - δ

/- **Concentration of Seiberg-Witten solutions, uniform form.** On a closed contact
three-manifold, a sequence of solutions of the Seiberg-Witten equations with parameter tending to
infinity, uniformly bounded lower-order coefficients, bounded energy and first component not
uniformly close to norm one forces a periodic orbit of the Reeb flow. -/
theorem exists_periodic_of_uniform_swSolutions [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [I.Boundaryless] {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)}
    {Rs : SmoothVectorField I (M := M)} (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam Rs) (𝓕 : ContactFrameAtlas lam dlam)
    (h : HasUniformEnergySolutions Rs 𝓕)
    (hR1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Rs x⟩ : TangentBundle I M))) :
    ∃ x : M, ∃ T : ℝ, 0 < T ∧ compactFlow Rs hR1 T x = x := by
  have hRs := contMDiff_reeb hE hc hR
  have := 𝓕.fintype
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨k, B, vol, hfin, r, σ, C, δ, hB1, hB, hvol, hC, hδ, hr, henergy, hnt⟩ := h
  set φ := compactFlow Rs hR1 with hφ
  have hcR : 0 < cR (3 * B) := by
    unfold cR
    have := Real.sqrt_nonneg (cW (3 * B))
    linarith
  have hcG : 0 < √(cG (3 * B)) :=
    Real.sqrt_pos.2 (by linarith [one_le_cG (B := 3 * B) (by linarith)])
  set τ := 1 / (16 * cR (3 * B)) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨r₁, hr₁⟩ := exists_le_half (fX 𝓕 Rs) (3 * B) δ hδ
  obtain ⟨c, hc0, hmass⟩ := exists_uniform_mass hE hc hR hRs hR1 𝓕 hvol hτ0
    (by positivity : 0 < 4 * √(cG (3 * B)))
  -- a tail of the sequence on which the parameter is large
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hr.eventually_ge_atTop (18 * (3 * B) ^ 2)).and (hr.eventually_ge_atTop r₁))
  have hr' : Tendsto (fun n ↦ r (n + n₀)) atTop atTop := hr.comp (tendsto_add_atTop_nat n₀)
  have h18 : ∀ n, 18 * (3 * B) ^ 2 ≤ r (n + n₀) := fun n ↦ (hn₀ _ (Nat.le_add_left _ _)).1
  have h1r : ∀ n, r₁ ≤ r (n + n₀) := fun n ↦ (hn₀ _ (Nat.le_add_left _ _)).2
  have h0r : ∀ n, 0 ≤ r (n + n₀) := fun n ↦ (by positivity : 0 ≤ 18 * (3 * B) ^ 2).trans (h18 n)
  let S : ∀ n, GlobalSystem I M (r (n + n₀)) (3 * B) := fun n ↦
    toGlobal hE hc hR (σ (n + n₀)) (h0r n) hB1 (hB (n + n₀))
  have hSX : ∀ n p, ∃ i, (S n).X p = fX 𝓕 Rs i := fun n p ↦ ⟨(σ (n + n₀)).i p, rfl⟩
  have hgrad : ∀ n, FrameGradientBound 𝓕 Rs (S n).sq (4 * √(cG (3 * B)) * √(r (n + n₀))) := by
    intro n x
    obtain ⟨p, hp⟩ := (S n).cover x
    exact ⟨(σ (n + n₀)).i p, (σ (n + n₀)).subset p hp, (S n).abs_along_sq_le (h18 n) p 0 hp,
      (S n).abs_along_sq_le (h18 n) p 1 hp, (S n).abs_along_sq_le (h18 n) p 2 hp⟩
  have hflow : ∀ n z, (S n).sq z ≤ 1 / 2 → ∀ t ∈ Icc 0 τ, (S n).sq (φ t z) ≤ 3 / 4 := by
    intro n z hz t ht
    have hd : ∀ t : ℝ, HasDerivAt (fun t ↦ (S n).sq (φ t z)) (along Rs (S n).sq (φ t z)) t :=
      hasDerivAt_comp_integralCurve (S n).contMDiff_sq (isMIntegralCurve_compactFlow hR1 z)
    have hb : ∀ x, ‖along Rs (S n).sq x‖ ≤ 4 * cR (3 * B) := by
      intro x
      obtain ⟨p, hp⟩ := (S n).cover x
      exact (S n).abs_along_zero_sq_le (h18 n) p hp
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hb _) (mem_univ (0 : ℝ)) (mem_univ t)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      φ.map_zero_apply] at h1
    have h2 : 4 * cR (3 * B) * t ≤ 4 * cR (3 * B) * τ :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h3 : 4 * cR (3 * B) * τ = 1 / 4 := by rw [hτ]; field_simp; norm_num
    linarith [(abs_le.1 h1).2]
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  refine exists_periodic_of_concentration φ hτ0 hc0 hC
    (fun n ↦ vol.withDensity fun x ↦ ENNReal.ofReal (r (n + n₀) * (1 - (S n).sq x)))
    (fun n ↦ ?_) (fun n ↦ {x | (S n).sq x ≤ 1 / 2}) (fun n ↦ {x | (S n).sq x ≤ 3 / 4})
    (fun n ↦ ?_) (fun n ↦ ?_) (Eventually.of_forall fun n z hz t ht ↦ hflow n z hz t ht)
    (fun x O hO ↦ ?_) (fun x U hU hxU ↦ ?_)
  · -- total mass
    obtain ⟨f, hf, hfC⟩ := henergy (n + n₀)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) hfC
    obtain ⟨p, hp⟩ := (S n).cover x
    rw [hf p x hp, (S n).sq_eq p hp]
    rfl
  · exact isClosed_le (S n).contMDiff_sq.continuous continuous_const
  · obtain ⟨p, y, hy, hy1⟩ := hnt (n + n₀)
    obtain ⟨q, z, hz, hz1⟩ := hr₁ _ (h1r n) (S n) (hSX n) ⟨p, y, hy, hy1⟩
    refine ⟨z, ?_⟩
    change (S n).sq z ≤ 1 / 2
    rw [(S n).sq_eq q hz]
    exact hz1
  · obtain ⟨r₂, O', hO', h2⟩ := exists_le_half_near (fX 𝓕 Rs) (3 * B) x hO
    refine ⟨O', hO', ?_⟩
    filter_upwards [hr'.eventually_ge_atTop r₂] with n hn
    rintro ⟨y, hy, hyO⟩
    obtain ⟨p, hp⟩ := (S n).cover y
    change (S n).sq y ≤ 3 / 4 at hy
    rw [(S n).sq_eq p hp] at hy
    obtain ⟨q, z, hz, hzO, hz1⟩ := h2 _ hn (S n) (hSX n) ⟨p, y, hp, hyO, hy⟩
    refine ⟨z, ?_, hzO⟩
    change (S n).sq z ≤ 1 / 2
    rw [(S n).sq_eq q hz]
    exact hz1
  · obtain ⟨V, hV, r₀, hr₀⟩ := hmass x U hU hxU
    refine ⟨V, hV, ?_⟩
    filter_upwards [hr'.eventually_ge_atTop r₀] with n hn
    rintro ⟨z, hz, hzV⟩
    rw [withDensity_apply _ hU.measurableSet]
    exact hr₀ _ hn (S n).sq (S n).contMDiff_sq (hgrad n) z hzV (hflow n z hz)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
