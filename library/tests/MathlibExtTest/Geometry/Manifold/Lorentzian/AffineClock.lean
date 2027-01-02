/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Lorentzian.AffineClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Lorentzian
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M) (k : ∀ x : M, TangentSpace I x) (hk : CMDiff ∞ (T% k)) (γ : ℝ → M)

-- Zero acceleration recovers the original velocity on the whole real line.
example (ha : ∀ x, S.connection k x (k x) = 0) (hγ : IsMIntegralCurve γ k) :
    S.IsGeodesicVelocityCurveOn (fun t ↦ ⟨γ t, k (γ t)⟩) univ := by
  obtain ⟨-, -, -, -, -, -, -, hgeo, hid, -⟩ := S.affine_reparametrization univ isOpen_univ
    k hk.contMDiffOn (fun _ ↦ 0) continuousOn_const (fun x _ ↦ by rw [ha, zero_smul])
    univ isOpen_univ convex_univ (mem_univ _) γ (mapsTo_univ _ _) (hγ.isMIntegralCurveOn _)
  obtain ⟨hψ, hu⟩ := hid (fun _ _ ↦ rfl)
  rw [funext (fun t ↦ hu (mem_univ t)), hψ.image_eq, image_id] at hgeo
  exact hgeo

-- With κ = 1 the clock is exp(t) - 1, and nullity persists on the image interval.
example (ha : ∀ x, S.connection k x (k x) = k x)
    (hγ : IsMIntegralCurveOn γ k (Ioi (-1))) (hn : ∀ t ∈ Ioi (-1), S.IsNull (γ t) (k (γ t))) :
    let ψ := fun t ↦ Real.exp t - 1
    let φ := Function.invFunOn ψ (Ioi (-1))
    let u : ℝ → TangentBundle I M := fun s ↦ ⟨γ (φ s), deriv φ s • k (γ (φ s))⟩
    S.IsGeodesicVelocityCurveOn u (ψ '' Ioi (-1)) ∧
      ∀ s ∈ ψ '' Ioi (-1), S.IsNull (u s).proj (u s).snd := by
  obtain ⟨-, -, -, -, -, -, -, hgeo, -, hnull⟩ := S.affine_reparametrization univ isOpen_univ
    k hk.contMDiffOn (fun _ ↦ 1) continuousOn_const (fun x _ ↦ by rw [ha, one_smul])
    (Ioi (-1)) isOpen_Ioi (convex_Ioi _) (by simp) γ (mapsTo_univ _ _) hγ
  have hψ : (fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (∫ _ in (0 : ℝ)..r, (1 : ℝ))) =
      fun t ↦ Real.exp t - 1 := by
    funext t
    simp [integral_exp]
  have h := And.intro hgeo (hnull hn)
  rw [hψ] at h
  exact h
