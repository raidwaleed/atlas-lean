/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.SmoothDependence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

@[expose] public section

/-!
# Smooth families of flows

Let `Q` and `E` be finite-dimensional real normed spaces and let `X : Q × E → E` be smooth and
bounded. For every parameter `q`, the vector field `X (q, ·)` has a global flow, and these flows
depend smoothly on time, on the parameter and on the initial point.
-/

noncomputable section

open scoped ContDiff Manifold
open Set

namespace Diffeomorph.Internal

variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded jointly smooth family of vector fields has a jointly smooth family of global flows. -/
theorem exists_smooth_family_flow {X : Q × E → E} (hX : ContDiff ℝ ∞ X) {B : ℝ}
    (hB : ∀ p, ‖X p‖ ≤ B) :
    ∃ φ : ℝ × (Q × E) → E, ContDiff ℝ ∞ φ ∧ (∀ p, φ (0, p) = p.2) ∧
      (∀ q x t, HasDerivAt (fun s ↦ φ (s, (q, x))) (X (q, φ (t, (q, x)))) t) ∧
      ∀ s t q x, φ (s + t, (q, x)) = φ (s, (q, φ (t, (q, x)))) := by
  let F : Q × E → Q × E := fun p ↦ (0, X p)
  have hF : ContDiff ℝ ∞ F := contDiff_const.prodMk hX
  have hFb : ∀ p, ‖F p‖ ≤ B := by
    intro p
    have h0 : 0 ≤ B := (norm_nonneg _).trans (hB p)
    simp only [F, Prod.norm_mk, norm_zero, sup_le_iff]
    exact ⟨h0, hB p⟩
  obtain ⟨ψ, hψ0, hψd, hψa⟩ := ODE.exists_global_flow_of_bounded
    (hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz hFb
  have hfst : ∀ t p, (ψ t p).1 = p.1 := by
    intro t p
    have hd : ∀ s, HasDerivAt (fun s ↦ (ψ s p).1) 0 s := fun s ↦ (hψd p s).fst
    have := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    rw [this, hψ0]
  have hψs : ContDiff ℝ ∞ (fun p : ℝ × (Q × E) ↦ ψ p.1 p.2) := by
    rw [← contDiffOn_univ, ← univ_prod_univ]
    refine ODE.contDiffOn_solutions (n := ⊤) (V := F) (U := univ) (t₀ := 0) le_top isOpen_univ
      isOpen_univ isOpen_univ ordConnected_univ hF.contDiffOn (mapsTo_univ _ _)
      (fun x _ ↦ hψ0 x) (fun x _ t _ ↦ (hψd x t).hasDerivWithinAt) (mem_univ _)
  have hpair : ∀ t q x, ψ t (q, x) = (q, (ψ t (q, x)).2) := fun t q x ↦
    Prod.ext (hfst t (q, x)) rfl
  refine ⟨fun p ↦ (ψ p.1 p.2).2, contDiff_snd.comp hψs, fun p ↦ by simp [hψ0], fun q x t ↦ ?_,
    fun s t q x ↦ ?_⟩
  · have h : HasDerivAt (fun s ↦ (ψ s (q, x)).2) (X (ψ t (q, x))) t := (hψd (q, x) t).snd
    rwa [hpair] at h
  · simp only
    rw [hψa, ← hpair]

omit [FiniteDimensional ℝ E] in
/-- Integral curves of a smooth vector field that agree at a time `a` agree at all earlier times. -/
lemma integralCurve_eq_of_le {X : E → E} (hX : ContDiff ℝ ∞ X) {f g : ℝ → E} {a : ℝ}
    (hf : ∀ t ≤ a, HasDerivAt f (X (f t)) t) (hg : ∀ t ≤ a, HasDerivAt g (X (g t)) t)
    (h : f a = g a) {t : ℝ} (ht : t ≤ a) : f t = g t := by
  -- reverse the time
  have hrev : ∀ {f : ℝ → E}, (∀ t ≤ a, HasDerivAt f (X (f t)) t) →
      IsIntegralCurveOn (fun s ↦ f (-s)) (fun _ x ↦ -X x) (Ici (-a)) := fun {f} hf s hs ↦ by
    simpa [Function.comp_def] using
      ((hf (-s) (neg_le.mp hs)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt
  simpa using MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn
    (hX.neg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz (hrev hf) (hrev hg) (by simpa)
    (neg_le_neg ht)

omit [FiniteDimensional ℝ E] in
/-- Integral curves of a smooth vector field that agree at one time agree at all times: Mathlib's
`isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless` for a vector field on a normed space. -/
theorem integralCurve_unique {X : E → E} (hX : ContDiff ℝ ∞ X) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (X (f t)) t) (hg : ∀ t, HasDerivAt g (X (g t)) t) {t₀ : ℝ}
    (h0 : f t₀ = g t₀) : f = g :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, E)) (v := X)
    (contMDiff_vectorSpace_iff_contDiff.mpr (hX.of_le (by simp)))
    (fun t ↦ (hf t).hasFDerivAt.hasMFDerivAt) (fun t ↦ (hg t).hasFDerivAt.hasMFDerivAt) h0

end Diffeomorph.Internal
