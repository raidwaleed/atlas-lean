/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SmoothAlgebra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Second derivatives along vector fields

In an extended chart, the iterated derivative of a function along two vector fields is a second
derivative plus a first-order term. This gives the commutator formula with the Lie bracket and the
second-derivative test along a vector field at a local maximum.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/- A vector field read in the extended chart at `x₀`. -/
noncomputable def chartVF (x₀ : M) (X : ∀ x : M, TangentSpace I x) : E → E :=
  mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I)

/- The derivative of a function read in an extended chart. -/
theorem fderiv_comp_extChartAt_symm {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (w : E) :
    fderiv ℝ (f ∘ (extChartAt I x₀).symm) y w = mvfderiv I f ((extChartAt I x₀).symm y)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y w) := by
  set φ := extChartAt I x₀
  have h1 : HasMFDerivAt 𝓘(ℝ, E) I φ.symm y (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y) := by
    have h2 := (mdifferentiableWithinAt_extChartAt_symm (I := I) hy).hasMFDerivWithinAt
    rw [I.range_eq_univ] at h2 ⊢
    exact hasMFDerivWithinAt_univ.1 h2
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ φ.symm) y
      ((mfderiv I 𝓘(ℝ, F) f (φ.symm y)).comp (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y)) :=
    ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1
  have h5 := h2.mfderiv
  rw [mfderiv_eq_fderiv] at h5
  exact congrArg (fun L ↦ L w) h5

/- The derivative along a vector field, in an extended chart. -/
theorem along_symm_eq_fderiv {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (x₀ : M)
    (X : ∀ x : M, TangentSpace I x) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    along X f ((extChartAt I x₀).symm y) =
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) y (chartVF x₀ X y) := by
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
  have h4 : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y (chartVF x₀ X y : E) =
      X ((extChartAt I x₀).symm y) := ((hinv.inverse_apply_eq).1 rfl).symm
  rw [fderiv_comp_extChartAt_symm hf x₀ hy, h4]
  rfl

/- A smooth vector field, read in the extended chart at `x₀`, is differentiable at the image of
`x₀`. -/
theorem differentiableAt_chartVF [CompleteSpace E] {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x₀ : M) :
    DifferentiableAt ℝ (chartVF x₀ X) (extChartAt I x₀ x₀) := by
  have h := contMDiffWithinAt_mpullbackWithin_extChartAt_symm (n := ∞) (m := 1) (s := univ)
    ((hX.of_le (by simp)) x₀).contMDiffWithinAt uniqueMDiffOn_univ (mem_univ x₀) (by simp)
  rw [preimage_univ, inter_univ] at h
  have h2 := h.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  rw [contMDiffAt_vectorSpace_iff_contDiffAt] at h2
  exact h2.differentiableAt (by simp)

/- A smooth function read in an extended chart is `C²` at the image of the base point. -/
theorem contDiffAt_comp_extChartAt_symm {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (x₀ : M) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
    (hf _).comp _ ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)))
  exact (contMDiffAt_iff_contDiffAt.1 h1).of_le (by simp)

/- The iterated derivative of a function along two vector fields, in the chart at the point. -/
private theorem along_along_eq [CompleteSpace E] {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {X Y : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) (x₀ : M) :
    along X (along Y f) x₀ =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ x₀)
        (chartVF x₀ X (extChartAt I x₀ x₀)) (chartVF x₀ Y (extChartAt I x₀ x₀)) +
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀)
        (fderiv ℝ (chartVF x₀ Y) (extChartAt I x₀ x₀) (chartVF x₀ X (extChartAt I x₀ x₀))) := by
  set φ := extChartAt I x₀ with hφ
  set y₀ := φ x₀ with hy₀
  have hy₀t : y₀ ∈ φ.target := mem_extChartAt_target x₀
  have hsymm : φ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have htn : φ.target ∈ 𝓝 y₀ := (isOpen_extChartAt_target x₀).mem_nhds hy₀t
  set fh : E → F := f ∘ φ.symm with hfh
  have hfhs := contDiffAt_comp_extChartAt_symm hf x₀
  have hD : DifferentiableAt ℝ (fderiv ℝ fh) y₀ :=
    (hfhs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 := along_symm_eq_fderiv (contMDiff_along hY hf) x₀ X hy₀t
  rw [hsymm] at h1
  rw [h1]
  have h2 : (along Y f ∘ φ.symm) =ᶠ[𝓝 y₀] fun y ↦ fderiv ℝ fh y (chartVF x₀ Y y) := by
    filter_upwards [htn] with y hy
    exact along_symm_eq_fderiv hf x₀ Y hy
  rw [h2.fderiv_eq]
  have h3 := (hD.hasFDerivAt.clm_apply (differentiableAt_chartVF hY x₀).hasFDerivAt).fderiv
  rw [h3]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

/- The commutator of two vector fields, as derivations of functions, is their Lie bracket. -/
theorem along_along_sub [CompleteSpace E] {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) (x₀ : M) :
    along X (along Y f) x₀ - along Y (along X f) x₀ = along (mlieBracket I X Y) f x₀ := by
  have hfhs := contDiffAt_comp_extChartAt_symm hf x₀
  have hsym : IsSymmSndFDerivAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
    hfhs.isSymmSndFDerivAt (by simp)
  rw [along_along_eq hf hY, along_along_eq hf hX,
    hsym (chartVF x₀ X (extChartAt I x₀ x₀)) (chartVF x₀ Y (extChartAt I x₀ x₀))]
  set φ := extChartAt I x₀ with hφ
  set y₀ := φ x₀ with hy₀
  set fh : E → F := f ∘ φ.symm with hfh
  have h4 : along (mlieBracket I X Y) f x₀ =
      fderiv ℝ fh y₀ (lieBracket ℝ (chartVF x₀ X) (chartVF x₀ Y) y₀) := by
    have hinv := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) x₀)
    have h1 : mfderiv I 𝓘(ℝ, E) φ x₀ (mlieBracket I X Y x₀) =
        lieBracket ℝ (chartVF x₀ X) (chartVF x₀ Y) y₀ := by
      have h0 : lieBracket ℝ (chartVF x₀ X) (chartVF x₀ Y) y₀ =
          lieBracketWithin ℝ (chartVF x₀ X) (chartVF x₀ Y) (φ.symm ⁻¹' univ ∩ range I) y₀ := by
        rw [preimage_univ, univ_inter, I.range_eq_univ, lieBracketWithin_univ]
      rw [h0]
      refine ((hinv.inverse_apply_eq).1 ?_).symm
      rw [← mlieBracketWithin_univ]
      exact mlieBracketWithin_apply.symm
    have h2 : HasMFDerivAt I 𝓘(ℝ, F) (fh ∘ φ) x₀
        ((fderiv ℝ fh y₀).comp (mfderiv I 𝓘(ℝ, E) φ x₀)) := by
      refine HasMFDerivAt.comp x₀ ?_
        (mdifferentiableAt_extChartAt (mem_chart_source H x₀)).hasMFDerivAt
      exact (hfhs.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h3 : f =ᶠ[𝓝 x₀] fh ∘ φ := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
      simp only [hfh, Function.comp_apply]
      rw [φ.left_inv hx]
    rw [along_congr_of_eventuallyEq h3, ← h1]
    unfold along mvfderiv
    rw [ContinuousLinearMap.comp_apply, h2.mfderiv]
    rfl
  rw [h4, lieBracket, map_sub]
  abel

/- **Second-derivative test along a vector field.** At a local maximum of a smooth function, its
derivative along a vector field vanishes and its second derivative along it is nonpositive. -/
theorem along_of_isLocalMax [CompleteSpace E] {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) {x₀ : M}
    (hmax : IsLocalMax g x₀) : along X g x₀ = 0 ∧ along X (along X g) x₀ ≤ 0 := by
  set φ := extChartAt I x₀ with hφ
  set y₀ := φ x₀ with hy₀
  have hy₀t : y₀ ∈ φ.target := mem_extChartAt_target x₀
  have hsymm : φ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have hmax' : IsLocalMax (g ∘ φ.symm) y₀ := by
    have hcont : ContinuousAt φ.symm y₀ := continuousAt_extChartAt_symm'' hy₀t
    have : ∀ᶠ y in 𝓝 (φ.symm y₀), g y ≤ g x₀ := by rw [hsymm]; exact hmax
    filter_upwards [hcont.eventually this] with y hy
    simpa [hsymm] using hy
  have h0 : fderiv ℝ (g ∘ φ.symm) y₀ = 0 := hmax'.fderiv_eq_zero
  constructor
  · have h1 := along_symm_eq_fderiv hg x₀ X hy₀t
    rw [hsymm] at h1
    rw [h1, h0]
    rfl
  · rw [along_along_eq hg hX, h0]
    have h2 :=
      MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.iteratedFDeriv_two_nonpos_of_isLocalMax
        (contDiffAt_comp_extChartAt_symm hg x₀) hmax' (chartVF x₀ X y₀)
    rw [iteratedFDeriv_two_apply] at h2
    rw [zero_apply, add_zero]
    exact h2

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
