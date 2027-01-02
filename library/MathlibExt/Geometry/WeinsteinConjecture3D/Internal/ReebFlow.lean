/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebField
public import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain
public import Mathlib.Dynamics.Flow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# The Reeb flow on a closed contact three-manifold

Integral curves of a smooth vector field are smooth, a `C¹` vector field on a compact Hausdorff
manifold without boundary generates a global continuous flow, and a Reeb vector field has a closed
orbit exactly when its flow has a periodic point.
-/

@[expose] public section

open Bundle Filter Module Set VectorField Function
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : ∀ x : M, TangentSpace I x}

/- A solution of an autonomous equation with a `C^n` right-hand side is `C^n`. -/
private theorem contDiffOn_of_autonomous {F : E → E} {u : Set E} {c : ℝ → E} {J : Set ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ n F u) (hJ : IsOpen J) (hcu : MapsTo c J u)
    (hc : ∀ t ∈ J, HasDerivAt c (F (c t)) t) : ContDiffOn ℝ n c J := by
  have hdiff : DifferentiableOn ℝ c J := fun t ht ↦
    (hc t ht).differentiableAt.differentiableWithinAt
  have key : ∀ k : ℕ, k ≤ n → ContDiffOn ℝ k c J := by
    intro k
    induction k with
    | zero =>
      intro _
      exact contDiffOn_zero.2 hdiff.continuousOn
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      push_cast
      rw [contDiffOn_succ_iff_deriv_of_isOpen hJ]
      refine ⟨hdiff, by simp, ?_⟩
      have h1 : ContDiffOn ℝ k (F ∘ c) J :=
        (hF.of_le (by exact_mod_cast (by omega : k ≤ n))).comp hk' hcu
      exact h1.congr fun t ht ↦ (hc t ht).deriv
  exact key n le_rfl

/- Integral curves of smooth vector fields on a manifold without boundary are smooth. -/
private theorem contMDiff_of_isMIntegralCurve [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) : ContMDiff 𝓘(ℝ) I ∞ γ := by
  rw [contMDiff_infty]
  intro n t₀
  set q := γ t₀ with hq
  set φ := extChartAt I q with hφ
  set F : E → E := fun y ↦ tangentCoordChange I (φ.symm y) q (φ.symm y) (v (φ.symm y)) with hF
  have hint : I.IsInteriorPoint q := BoundarylessManifold.isInteriorPoint
  have hFn : ContDiffAt ℝ n F (φ q) :=
    ((contMDiffAt_iff.mp ((hv.of_le (by exact_mod_cast le_top)) q)).2.contDiffAt
      (range_mem_nhds_isInteriorPoint hint)).snd
  obtain ⟨u, hu, hFu⟩ := hFn.contDiffOn le_rfl (by simp)
  have hγc : ContinuousAt γ t₀ := hγ.continuous.continuousAt
  have hcc : ContinuousAt (φ ∘ γ) t₀ := (continuousAt_extChartAt (I := I) q).comp hγc
  have hev := (hγ.isMIntegralCurveAt t₀).eventually_hasDerivAt
  have hsrc : ∀ᶠ t in 𝓝 t₀, γ t ∈ φ.source :=
    hγc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) q)
  have hu' : ∀ᶠ t in 𝓝 t₀, (φ ∘ γ) t ∈ u := by
    have hu2 : u ∈ 𝓝 ((φ ∘ γ) t₀) := by simpa using hu
    exact hcc.preimage_mem_nhds hu2
  obtain ⟨J, hJsub, hJo, htJ⟩ := eventually_nhds_iff.1 ((hev.and hsrc).and hu')
  have hcd : ContDiffOn ℝ n (φ ∘ γ) J := by
    refine contDiffOn_of_autonomous (F := F) hFu hJo (fun t ht ↦ (hJsub t ht).2) fun t ht ↦ ?_
    have h1 := (hJsub t ht).1.1
    have h2 : φ.symm ((φ ∘ γ) t) = γ t := φ.left_inv (hJsub t ht).1.2
    have h3 : F ((φ ∘ γ) t) = tangentCoordChange I (γ t) q (γ t) (v (γ t)) :=
      congrArg (fun z : M ↦ (tangentCoordChange I z q z (v z) : E)) h2
    rw [h3]
    exact h1
  refine (contMDiffAt_iff_target).2 ⟨hγc, ?_⟩
  exact (hcd.contDiffAt (hJo.mem_nhds htJ)).contMDiffAt

variable [IsManifold I 1 M] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/- The global flow of a `C¹` vector field on a compact Hausdorff manifold without boundary. -/
noncomputable def compactFlow (v : ∀ x : M, TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) : Flow ℝ M where
  toFun t x := maximalMFlow v (t, x)
  cont' := by
    have h := continuousOn_maximalMFlow hv
    rw [maximalMFlowDomain_eq_univ_of_compactSpace hv, continuousOn_univ] at h
    exact h
  map_add' t₁ t₂ x := by
    have h := maximalMFlowDomain_eq_univ_of_compactSpace hv
    exact (maximalMFlow_add hv (by rw [h]; trivial) (by rw [h]; trivial)).symm
  map_zero' x := maximalMFlow_zero v x

/- The curves `t ↦ φ_t(x)` of the global flow are integral curves. -/
theorem isMIntegralCurve_compactFlow
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    IsMIntegralCurve (fun t ↦ compactFlow v hv t x) v := by
  have h1 := isMIntegralCurveOn_maximalMIntegralCurve hv x
  have h2 : maximalMIntegralCurveDomain v x = univ := by
    have h := maximalMFlowDomain_eq_univ_of_compactSpace hv
    refine eq_univ_of_forall fun t ↦ ?_
    have : (t, x) ∈ maximalMFlowDomain v := by rw [h]; trivial
    exact this
  rw [h2, ← isMIntegralCurve_iff_isMIntegralCurveOn] at h1
  exact h1

/- An integral curve is an orbit of the global flow. -/
private theorem eq_compactFlow
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (t : ℝ) : γ t = compactFlow v hv t (γ 0) := by
  have := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv hγ
    (isMIntegralCurve_compactFlow hv (γ 0)) (by simp [(compactFlow v hv).map_zero_apply])
  exact congrFun this t

end General

section Reeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {R : ∀ x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/- Smooth integral curves in the sense of the statement are Mathlib's integral curves. -/
private theorem isIntegralCurve_iff [BoundarylessManifold I M]
    (hR : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M))) {γ : ℝ → M} :
    IsIntegralCurve I R γ ↔ IsMIntegralCurve γ R := by
  constructor
  · rintro ⟨hs, hd⟩ t
    have h := ((hs t).mdifferentiableAt (by simp)).hasMFDerivAt
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun (s : ℝ) ↦ ?_)
    have h1 : mfderiv 𝓘(ℝ) I γ t (s • (1 : ℝ)) = s • R (γ t) := by
      rw [← hd t]
      exact (mfderiv 𝓘(ℝ) I γ t).map_smul s (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h1
    exact h1
  · intro h
    refine ⟨contMDiff_of_isMIntegralCurve hR h, fun t ↦ ?_⟩
    rw [(h t).mfderiv]
    exact one_smul ℝ (R (γ t))

variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/- **Closed orbits are periodic points of the flow.** For a nowhere-vanishing smooth vector field
on a closed manifold, a closed orbit exists exactly when some point returns to itself after a
positive time. -/
theorem hasClosedReebOrbit_iff
    (hR : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (hR1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)))
    (h0 : ∀ x, R x ≠ 0) :
    HasClosedReebOrbit I R ↔ ∃ x : M, ∃ T : ℝ, 0 < T ∧ compactFlow R hR1 T x = x := by
  constructor
  · rintro ⟨γ, T, hT, hper, hγ, -⟩
    refine ⟨γ 0, T, hT, ?_⟩
    rw [← eq_compactFlow hR1 ((isIntegralCurve_iff hR).1 hγ) T]
    simpa using hper 0
  · rintro ⟨x, T, hT, hx⟩
    have hint := isMIntegralCurve_compactFlow hR1 x
    refine ⟨fun t ↦ compactFlow R hR1 t x, T, hT, ?_, (isIntegralCurve_iff hR).2 hint, ?_⟩
    · intro t
      change compactFlow R hR1 (t + T) x = compactFlow R hR1 t x
      rw [Flow.map_add, hx]
    · by_contra! hcon
      have hconst : (fun t ↦ compactFlow R hR1 t x) = fun _ ↦ x := by
        funext t
        rw [hcon t 0, Flow.map_zero_apply]
      have h1 := hint 0
      rw [hconst] at h1
      have h2 := h1.mfderiv
      rw [mfderiv_const] at h2
      have h3 : (0 : TangentSpace I x) = (1 : ℝ) • R x := congrArg (fun L ↦ L (1 : ℝ)) h2
      rw [one_smul] at h3
      exact h0 x h3.symm

end Reeb

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
