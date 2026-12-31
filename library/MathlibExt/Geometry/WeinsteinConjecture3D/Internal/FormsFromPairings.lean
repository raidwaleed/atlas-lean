/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FrameCalculus

import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smooth one-forms from smooth pairings

A family of covectors on a Hausdorff manifold is a smooth one-form as soon as its pairing with
every smooth vector field is a smooth function.
-/

@[expose] public section

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/- **Smooth one-forms from smooth pairings.** A field of covectors whose values on all smooth
vector fields are smooth functions is a smooth one-form. -/
theorem exists_oneForm_of_apply (φ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (h : ∀ X : SmoothVectorField I (M := M), ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ φ x (X x))) :
    ∃ a : OneForm I (M := M), ∀ x, a x = φ x := by
  refine ⟨⟨φ, fun x₀ ↦ (contMDiffAt_section_iff x₀).2 ?_⟩, fun x ↦ rfl⟩
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let b := Module.finBasis ℝ E
  -- the coordinate of `φ` in terms of its values on a local frame
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  have hkey : (fun x ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, φ x⟩).2) =ᶠ[𝓝 x₀]
      fun x ↦ ∑ i, (φ x (e.localFrame b i x)) • c i := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    ext u
    rw [coord_oneForm x₀ x hx, ← he]
    have h1 : e.symm x u = ∑ i, b.repr u i • e.localFrame b i x := by
      conv_lhs => rw [← b.sum_repr u]
      rw [← e.symmL_apply (R := ℝ) hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, e.symmL_apply hx]
      simp [e.localFrame_apply_of_mem_baseSet b hx, Trivialization.basisAt]
    rw [h1, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hkey
  refine ContMDiffAt.sum fun i _ ↦ ?_
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ φ x (e.localFrame b i x)) x₀ := by
    obtain ⟨S, hS⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet ∞ b i) hx₀
    refine (h S x₀).congr_of_eventuallyEq ?_
    filter_upwards [hS] with y hy
    rw [hy]
  exact hs.smul contMDiffAt_const

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
