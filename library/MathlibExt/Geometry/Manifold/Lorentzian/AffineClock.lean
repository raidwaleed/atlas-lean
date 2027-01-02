/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Affine reparametrization of integral curves with tangential acceleration

An increasing change of parameter cancels the tangential acceleration in the weak
geodesic equation. Its inverse is needed only on the image of the original interval.
-/

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace Lorentzian.Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem geodesic_of_inverse_deriv (S : Spacetime I M)
    {k : ∀ x : M, TangentSpace I x} {γ : ℝ → M} {J J' : Set ℝ} {φ q : ℝ → ℝ}
    (hJ : IsOpen J) (hγ : IsMIntegralCurveOn γ k J)
    (hk : ∀ t ∈ J, MDiffAt (T% k) (γ t))
    (ha : ∀ t ∈ J, S.connection k (γ t) (k (γ t)) = q t • k (γ t))
    (hm : MapsTo φ J' J) (hd : ∀ s ∈ J', HasDerivAt φ (deriv φ s) s)
    (hdd : ∀ s ∈ J', HasDerivAt (deriv φ) (-q (φ s) * deriv φ s ^ 2) s) :
    S.IsGeodesicVelocityCurveOn (fun s ↦ ⟨γ (φ s), deriv φ s • k (γ (φ s))⟩) J' := by
  have hvel (t) (ht : t ∈ J) := (hγ t ht).hasMFDerivAt (hJ.mem_nhds ht)
  constructor
  · intro s hs
    have hφ := hasMFDerivAt_iff_hasFDerivAt.mpr (hd s hs).hasFDerivAt
    have hc := (hvel (φ s) (hm hs)).comp s hφ
    have heq := ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton
      (R₁ := ℝ) (x := k (γ (φ s))) (c := deriv φ s)
    exact (hc.congr_mfderiv heq).hasMFDerivWithinAt
  · intro s hs W hW
    have ht := hm hs
    let F := fun x ↦ S.g x (k x) (W x)
    have hF : MDiffAt F (γ (φ s)) := by
      have h := (S.contMDiff.mdifferentiableAt (by simp) (x := γ (φ s))).clm_bundle_apply₂
        (hk _ ht) hW
      rw [mdifferentiableAt_totalSpace] at h
      exact h.2
    -- Differentiate the metric pairing along the original integral curve.
    have hp : HasDerivAt (F ∘ γ) (q (φ s) * F (γ (φ s)) +
        S.g (γ (φ s)) (k (γ (φ s))) (S.connection W (γ (φ s)) (k (γ (φ s))))) (φ s) := by
      have hc : HasFDerivAt (F ∘ γ) ((mfderiv I 𝓘(ℝ, ℝ) F (γ (φ s))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (k (γ (φ s))))) (φ s) :=
        (hF.hasMFDerivAt.comp (φ s) (hvel _ ht)).hasFDerivAt
      have hscalar := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) hc
      refine hscalar.congr_deriv ?_
      change mfderiv I 𝓘(ℝ, ℝ) F (γ (φ s)) ((1 : ℝ) • k (γ (φ s))) = _
      dsimp only [F]
      rw [one_smul, S.metric_compatible k W _ (hk _ ht) hW, ha _ ht]
      simp only [map_smul, smul_apply, smul_eq_mul]
      rfl
    -- In the new parameter the derivative of the scale cancels the acceleration term.
    dsimp only
    simp only [map_smul, smul_apply, smul_eq_mul]
    refine ((hdd s hs).mul (hp.comp s (hd s hs))).hasDerivWithinAt.congr_deriv ?_
    simp only [Function.comp_apply, F]
    ring

private theorem positive_inverse_clock {J : Set ℝ} (hJ : IsOpen J) (hconv : Convex ℝ J)
    (h0 : 0 ∈ J) {q : ℝ → ℝ} (hq : ContinuousOn q J) :
    let ψ := fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (∫ ρ in (0 : ℝ)..r, q ρ)
    let J' := ψ '' J
    let φ := Function.invFunOn ψ J
    StrictMonoOn ψ J ∧ DifferentiableOn ℝ ψ J ∧ IsOpen J' ∧ Convex ℝ J' ∧
      (∀ s ∈ J', 0 < deriv φ s) ∧
      (∀ s ∈ J', HasDerivAt (deriv φ) (-q (φ s) * deriv φ s ^ 2) s) ∧
      ((∀ t ∈ J, q t = 0) → EqOn ψ id J) := by
  intro ψ J' φ
  let c := fun t ↦ ∫ ρ in (0 : ℝ)..t, q ρ
  have primitive {f : ℝ → ℝ} (hf : ContinuousOn f J) (t : ℝ) (ht : t ∈ J) :
      HasStrictDerivAt (fun r ↦ ∫ ρ in (0 : ℝ)..r, f ρ) (f t) t :=
    intervalIntegral.integral_hasStrictDerivAt_right
      (hf.mono (hconv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter hJ _ ht) (hf.continuousAt (hJ.mem_nhds ht))
  have hc (t) (ht : t ∈ J) : HasDerivAt c (q t) t := (primitive hq t ht).hasDerivAt
  have hcont : ContinuousOn c J := fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt
  have hψ (t) (ht : t ∈ J) : HasStrictDerivAt ψ (Real.exp (c t)) t := primitive hcont.rexp t ht
  have hd : DifferentiableOn ℝ ψ J := fun t ht ↦
    (hψ t ht).hasDerivAt.differentiableAt.differentiableWithinAt
  have hmono : StrictMonoOn ψ J := by
    refine strictMonoOn_of_deriv_pos hconv hd.continuousOn fun t ht ↦ ?_
    rw [(hψ t (interior_subset ht)).hasDerivAt.deriv]
    exact Real.exp_pos _
  have hopen : IsOpen J' := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    rw [← (hψ t ht).map_nhds_eq (Real.exp_pos _).ne']
    exact image_mem_map (hJ.mem_nhds ht)
  have hleft : LeftInvOn φ ψ J := hmono.injOn.leftInvOn_invFunOn
  have hm : MapsTo φ J' J := hleft.mapsTo hmono.injOn.bijOn_image.surjOn
  -- Express the reciprocal as an exponential so the second derivative has no denominator.
  have hinv (s) (hs : s ∈ J') : HasDerivAt φ (Real.exp (-c (φ s))) s := by
    obtain ⟨t, ht, rfl⟩ := hs
    rw [hleft ht, Real.exp_neg]
    exact ((hψ t ht).to_local_left_inverse (Real.exp_pos _).ne'
      (eventually_of_mem (hJ.mem_nhds ht) fun _ hx ↦ hleft hx)).hasDerivAt
  refine ⟨hmono, hd, hopen, (hconv.isPreconnected.image ψ hd.continuousOn).convex, ?_, ?_, ?_⟩
  · intro s hs
    rw [(hinv s hs).deriv]
    exact Real.exp_pos _
  · intro s hs
    have heq : deriv φ =ᶠ[𝓝 s] fun r ↦ Real.exp (-c (φ r)) :=
      eventually_of_mem (hopen.mem_nhds hs) fun r hr ↦ (hinv r hr).deriv
    refine ((((hc _ (hm hs)).comp s (hinv s hs)).neg.exp).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [(hinv s hs).deriv]
    simp only [Pi.neg_apply, Function.comp_apply]
    ring
  · intro hz t ht
    have hzero (r) (hr : r ∈ J) : c r = 0 := by
      have heq : EqOn q (fun _ ↦ 0) (uIcc 0 r) := fun x hx ↦
        hz x (hconv.ordConnected.uIcc_subset h0 hr hx)
      simp [c, intervalIntegral.integral_congr heq]
    have hone : EqOn (fun r ↦ Real.exp (c r)) (fun _ ↦ 1) (uIcc 0 t) := by
      intro r hr
      exact (congrArg Real.exp (hzero r (hconv.ordConnected.uIcc_subset h0 ht hr))).trans
        Real.exp_zero
    change (∫ r in (0 : ℝ)..t, Real.exp (c r)) = t
    rw [intervalIntegral.integral_congr hone]
    simp

/-- **Affine reparametrization of integral curves with tangential acceleration.**
Let $S$ be a spacetime and $U$ an open set. Let $k$ be a smooth vector field on $U$ and
$\kappa$ a continuous real function there with $\nabla_k k = \kappa k$. Let $J$ be an open
interval containing zero and $\gamma : J \to U$ an integral curve of $k$. Then
$$\psi(t) = \int_0^t \exp\left(\int_0^r \kappa(\gamma(\rho))\,d\rho\right)dr$$
is a strictly increasing differentiable bijection from $J$ onto an open interval $J'$.
Its inverse $\varphi$ has positive derivative on $J'$, and the velocity
$u(s) = \varphi'(s) k(\gamma(\varphi(s)))$ over $\gamma \circ \varphi$ is a geodesic velocity
curve there. If $\kappa$ vanishes along $\gamma$, then $\psi$ is the identity and $u$ is
$k$ along $\gamma$. If $k$ is null along $\gamma$, then $u$ is null on $J'$.

Derived here. -/
public theorem affine_reparametrization (S : Spacetime I M) (U : Set M) (hU : IsOpen U)
    (k : ∀ x : M, TangentSpace I x) (hk : CMDiff[U] ∞ (T% k))
    (κ : M → ℝ) (hκ : ContinuousOn κ U) (ha : ∀ x ∈ U, S.connection k x (k x) = κ x • k x)
    (J : Set ℝ) (hJ : IsOpen J) (hconv : Convex ℝ J) (h0 : 0 ∈ J)
    (γ : ℝ → M) (hm : MapsTo γ J U) (hγ : IsMIntegralCurveOn γ k J) :
    let ψ := fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (∫ ρ in (0 : ℝ)..r, κ (γ ρ))
    let J' := ψ '' J
    let φ := Function.invFunOn ψ J
    let u : ℝ → TangentBundle I M := fun s ↦ ⟨γ (φ s), deriv φ s • k (γ (φ s))⟩
    StrictMonoOn ψ J ∧ DifferentiableOn ℝ ψ J ∧ BijOn ψ J J' ∧ IsOpen J' ∧ Convex ℝ J' ∧
      InvOn φ ψ J J' ∧ (∀ s ∈ J', 0 < deriv φ s) ∧ S.IsGeodesicVelocityCurveOn u J' ∧
      ((∀ t ∈ J, κ (γ t) = 0) → EqOn ψ id J ∧ EqOn u (fun t ↦ ⟨γ t, k (γ t)⟩) J) ∧
      ((∀ t ∈ J, S.IsNull (γ t) (k (γ t))) → ∀ s ∈ J', S.IsNull (u s).proj (u s).snd) := by
  intro ψ J' φ u
  obtain ⟨hmono, hd, hopen, hc, hpos, hdd, hid⟩ :=
    positive_inverse_clock hJ hconv h0 (hκ.comp hγ.continuousOn hm)
  have hb : BijOn ψ J J' := hmono.injOn.bijOn_image
  have hi : InvOn φ ψ J J' := hb.invOn_invFunOn
  have hφ : MapsTo φ J' J := hb.surjOn.mapsTo_invFunOn
  refine ⟨hmono, hd, hb, hopen, hc, hi, hpos, ?_, ?_, ?_⟩
  · refine S.geodesic_of_inverse_deriv hJ hγ ?_ (fun t ht ↦ ha _ (hm ht)) hφ ?_ hdd
    · exact fun t ht ↦ (hk.contMDiffAt (hU.mem_nhds (hm ht))).mdifferentiableAt (by simp)
    · exact fun s hs ↦ (differentiableAt_of_deriv_ne_zero (hpos s hs).ne').hasDerivAt
  · intro hz
    have hφid : EqOn φ id J := fun _ ht ↦ (congrArg φ (hid hz ht).symm).trans (hi.1 ht)
    refine ⟨hid hz, fun t ht ↦ ?_⟩
    simp only [u, hφid.deriv hJ ht, deriv_id, one_smul]
    exact congrArg (fun r ↦ (⟨γ r, k (γ r)⟩ : TangentBundle I M)) (hφid ht)
  · intro hnull s hs
    obtain ⟨hne, heq⟩ := hnull _ (hφ hs)
    refine ⟨smul_ne_zero (hpos s hs).ne' hne, ?_⟩
    simp only [u, map_smul, smul_apply, heq, smul_zero]

end Lorentzian.Spacetime
