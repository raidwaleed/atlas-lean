/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SeibergWitten
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebFlow
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vector fields as derivations of the algebra of smooth complex-valued functions

The smooth complex-valued functions on a manifold form an algebra over the reals, on which smooth
vector fields act as derivations. This file proves that the derivative along a field is local,
satisfies the product rule, and commutes with continuous linear maps and with conjugation.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

/- A common bound for finitely many continuous functions on a compact space. -/
theorem exists_norm_le {X F J : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup F]
    [Finite J] {f : J → X → F} (hf : ∀ j, Continuous (f j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j x, ‖f j x‖ ≤ K := by
  have := Fintype.ofFinite J
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x j ↦ f j x)
    (continuous_pi hf).continuousOn
  exact ⟨|K|, abs_nonneg K, fun j x ↦
    (norm_le_pi_norm _ j).trans ((hK x (mem_univ x)).trans (le_abs_self K))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Along

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : ∀ x : M, TangentSpace I x} {f g : M → F} {x : M}

/- The derivative along a field of the sum of two functions that are differentiable at the
point. -/
theorem along_add (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    along X (fun y ↦ f y + g y) x = along X f x + along X g x := by
  unfold along
  rw [mvfderiv_fun_add hf hg]
  rfl

/- Two functions that agree near a point have the same derivative along a field at the point. -/
theorem along_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) : along X f x = along X g x := by
  unfold along mvfderiv
  rw [h.mfderiv_eq]
  rfl

/- The derivative of a constant function along a field is zero. -/
theorem along_const (c : F) : along X (fun _ : M ↦ c) x = 0 := by
  unfold along
  rw [mvfderiv_const]
  rfl

/- Derivatives commute with continuous linear maps. -/
theorem along_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    along X (fun y ↦ L (f y)) x = L (along X f x) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, G) (fun y ↦ L (f y)) x
      (L.comp (mfderiv I 𝓘(ℝ, F) f x)) :=
    L.hasMFDerivAt.comp x hf.hasMFDerivAt
  unfold along mvfderiv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1.mfderiv]
  rfl

/- The product rule for an operator-valued function applied to a vector-valued function. -/
theorem along_clm_apply {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {X : ∀ x : M, TangentSpace I x}
    {A : M → V₁ →L[ℝ] V₂} {f : M → V₁} {x : M}
    (hA : MDifferentiableAt I 𝓘(ℝ, V₁ →L[ℝ] V₂) A x) (hf : MDifferentiableAt I 𝓘(ℝ, V₁) f x) :
    along X (fun y ↦ A y (f y)) x = A x (along X f x) + along X A x (f x) := by
  have hp : MDifferentiableAt I 𝓘(ℝ, (V₁ →L[ℝ] V₂) × V₁) (fun y ↦ (A y, f y)) x :=
    hA.prodMk_space hf
  have h1 : (along X (fun y ↦ (A y, f y)) x).1 = along X A x :=
    (along_clm (ContinuousLinearMap.fst ℝ (V₁ →L[ℝ] V₂) V₁) hp).symm
  have h2 : (along X (fun y ↦ (A y, f y)) x).2 = along X f x :=
    (along_clm (ContinuousLinearMap.snd ℝ (V₁ →L[ℝ] V₂) V₁) hp).symm
  have h3 : HasFDerivAt (fun p : (V₁ →L[ℝ] V₂) × V₁ ↦ p.1 p.2) _ (A x, f x) :=
    hasFDerivAt_fst.clm_apply hasFDerivAt_snd
  have h4 : HasMFDerivAt I 𝓘(ℝ, V₂) (fun y ↦ A y (f y)) x _ :=
    HasMFDerivAt.comp x h3.hasMFDerivAt hp.hasMFDerivAt
  rw [← h1, ← h2]
  unfold along mvfderiv
  rw [h4.mfderiv]
  rfl

/- The product rule for complex-valued functions. -/
theorem along_mul {f g : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    along X (fun y ↦ f y * g y) x = f x * along X g x + g x * along X f x := by
  have h1 := hf.hasMFDerivAt.mul' hg.hasMFDerivAt
  unfold along mvfderiv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have h2 : mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y * g y) x = _ := h1.mfderiv
  rw [h2]
  have h3 : ∀ A B : ℂ, f x * A + B * g x = f x * A + g x * B := fun A B ↦ by ring
  exact h3 _ _

end Along

variable [IsManifold I ∞ M]

/- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem contMDiff_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) : ContMDiff I 𝓘(ℝ, F) ∞ (along X f) :=
  ContMDiff.mvfderiv hf hX (by simp)

/- Covariant derivatives commute with the multiplication by a constant. -/
theorem cov_const_mul (a : OneForm I (M := M)) (X : SmoothVectorField I (M := M))
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (d : ℂ) (x : M) :
    cov a X (fun y ↦ d * f y) x = d * cov a X f x := by
  unfold cov
  rw [along_mul (mdifferentiableAt_const (c := d)) ((hf x).mdifferentiableAt (by simp)),
    along_const]
  ring

variable (I M) in
omit [IsManifold I ∞ M] in
/- The algebra of smooth complex-valued functions. -/
def Sm : Subalgebra ℝ (M → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f}
  mul_mem' := fun {f g} hf hg ↦ by
    have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2) := contDiff_mul
    exact h.contMDiff.comp (hf.prodMk_space hg)
  add_mem' := fun {f g} hf hg ↦ hf.add hg
  algebraMap_mem' := fun r ↦ contMDiff_const

omit [IsManifold I ∞ M] in
/- The elements of `Sm I M` are differentiable at every point. -/
theorem Sm.mdiff (f : Sm I M) (x : M) : MDifferentiableAt I 𝓘(ℝ, ℂ) (f : M → ℂ) x :=
  (f.2 x).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] in
/- The value of a sum in `Sm I M` is the sum of the values. -/
@[simp] theorem Sm.add_apply (f g : Sm I M) (x : M) : (f + g : Sm I M).1 x = f.1 x + g.1 x := rfl

omit [IsManifold I ∞ M] in
/- The value of a product in `Sm I M` is the product of the values. -/
@[simp] theorem Sm.mul_apply (f g : Sm I M) (x : M) : (f * g : Sm I M).1 x = f.1 x * g.1 x := rfl

omit [IsManifold I ∞ M] in
/- The value of a difference in `Sm I M` is the difference of the values. -/
@[simp] theorem Sm.sub_apply (f g : Sm I M) (x : M) : (f - g : Sm I M).1 x = f.1 x - g.1 x := rfl

omit [IsManifold I ∞ M] in
/- The value of the negative of an element of `Sm I M` is the negative of its value. -/
@[simp] theorem Sm.neg_apply (f : Sm I M) (x : M) : (-f : Sm I M).1 x = -f.1 x := rfl

omit [IsManifold I ∞ M] in
/- The zero element of `Sm I M` is the function with value zero. -/
@[simp] theorem Sm.zero_apply (x : M) : (0 : Sm I M).1 x = 0 := rfl

omit [IsManifold I ∞ M] in
/- The unit element of `Sm I M` is the function with value one. -/
@[simp] theorem Sm.one_apply (x : M) : (1 : Sm I M).1 x = 1 := rfl

variable (I M) in
omit [IsManifold I ∞ M] in
/- A constant function as a smooth function. -/
def Sm.const (c : ℂ) : Sm I M := ⟨fun _ ↦ c, contMDiff_const⟩

omit [IsManifold I ∞ M] in
/- The value of a constant function in `Sm I M`. -/
@[simp] theorem Sm.const_apply (c : ℂ) (x : M) : (Sm.const I M c).1 x = c := rfl

omit [IsManifold I ∞ M] in
/- The complex conjugate of a smooth function. -/
noncomputable def Sm.conj (f : Sm I M) : Sm I M :=
  ⟨fun x ↦ conj (f.1 x), Complex.conjCLE.contDiff.contMDiff.comp f.2⟩

omit [IsManifold I ∞ M] in
/- The value of `Sm.conj f` is the complex conjugate of the value of `f`. -/
@[simp] theorem Sm.conj_apply (f : Sm I M) (x : M) : (Sm.conj f).1 x = conj (f.1 x) := rfl

/- A smooth vector field as a derivation of the algebra of smooth functions. -/
noncomputable def der (X : SmoothVectorField I (M := M)) : Derivation ℝ (Sm I M) (Sm I M) :=
  Derivation.mk'
    { toFun := fun f ↦ ⟨along X f.1, contMDiff_along X.contMDiff f.2⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun x ↦ along_add (Sm.mdiff f x) (Sm.mdiff g x))
      map_smul' := fun c f ↦ Subtype.ext (funext fun x ↦
        along_clm (c • ContinuousLinearMap.id ℝ ℂ) (Sm.mdiff f x)) }
    fun f g ↦ Subtype.ext (funext fun x ↦ along_mul (Sm.mdiff f x) (Sm.mdiff g x))

/- The value of `der X f` is the derivative of `f` along `X`. -/
theorem der_apply (X : SmoothVectorField I (M := M)) (f : Sm I M) (x : M) :
    (der X f).1 x = along X f.1 x := rfl

/- The derivative of a constant function is zero. -/
theorem der_const (X : SmoothVectorField I (M := M)) (c : ℂ) : der X (Sm.const I M c) = 0 :=
  Subtype.ext (funext fun _ ↦ along_const c)

/- The derivative along a real vector field commutes with complex conjugation. -/
theorem der_conj (X : SmoothVectorField I (M := M)) (f : Sm I M) :
    der X (Sm.conj f) = Sm.conj (der X f) :=
  Subtype.ext (funext fun x ↦ along_clm Complex.conjCLE.toContinuousLinearMap (Sm.mdiff f x))

/- The product rule for the derivative of the product of two elements of `Sm I M`, at a point. -/
theorem der_mul_apply (X : SmoothVectorField I (M := M)) (f g : Sm I M) (x : M) :
    (der X (f * g)).1 x = f.1 x * (der X g).1 x + g.1 x * (der X f).1 x := by
  rw [Derivation.leibniz]
  rfl

/- Derivatives are local. -/
theorem der_congr (X : SmoothVectorField I (M := M)) {f g : Sm I M} {V : Set M} (hV : IsOpen V)
    (h : ∀ x ∈ V, f.1 x = g.1 x) : ∀ x ∈ V, (der X f).1 x = (der X g).1 x := fun _ hx ↦
  along_congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hx) h)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
