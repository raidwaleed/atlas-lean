/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.LocalSystem
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.Commutator

import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Calculus in a contact frame

Pairings of forms with vector fields are smooth functions. The Reeb field and a contact frame form
a frame of the tangent bundle, whose structure functions are given by globally smooth functions.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/- A smooth real function as a smooth complex-valued function. -/
noncomputable def Sm.ofReal (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : Sm I M :=
  ⟨fun x ↦ (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf⟩

/- The value of a real function regarded as an element of `Sm I M`. -/
@[simp] theorem Sm.ofReal_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (Sm.ofReal f hf).1 x = (f x : ℂ) := rfl

/- A real function is equal to its complex conjugate. -/
private theorem Sm.conj_ofReal (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Sm.conj (Sm.ofReal f hf) = Sm.ofReal f hf :=
  Subtype.ext (funext fun _ ↦ Complex.conj_ofReal _)

variable [IsManifold I ∞ M]

/- The value of a smooth one-form on a smooth vector field is a smooth function. -/
theorem contMDiff_oneForm_apply (a : OneForm I (M := M)) {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ a x (X x)) := by
  intro x₀
  -- in the trivialization at `x₀` both factors are smooth functions
  refine (((contMDiffAt_section_iff x₀).1 (a.contMDiff x₀)).clm_apply
    ((contMDiffAt_section_iff x₀).1 (hX x₀))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  rw [coord_oneForm x₀ x hx, Trivialization.symm_apply_apply_mk _ hx]

/- The value of a smooth two-form on two smooth vector fields is a smooth function. -/
theorem contMDiff_twoForm_apply (b : TwoForm I (M := M)) {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (X x) (Y x)) := by
  -- the contraction of the two-form with the first field is a one-form
  let c : OneForm I (M := M) := ⟨fun x ↦ b x (X x), fun x ↦
    ContMDiffAt.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ) (b.contMDiff x) (hX x)⟩
  exact contMDiff_oneForm_apply c hY

/- The function `x ↦ a_x(X_x)`. -/
noncomputable def ev₁ (a : OneForm I (M := M)) (X : SmoothVectorField I (M := M)) : Sm I M :=
  Sm.ofReal (fun x ↦ a x (X x)) (contMDiff_oneForm_apply a X.contMDiff)

/- The function `x ↦ b_x(X_x, Y_x)`. -/
noncomputable def ev₂ (b : TwoForm I (M := M)) (X Y : SmoothVectorField I (M := M)) : Sm I M :=
  Sm.ofReal (fun x ↦ b x (X x) (Y x)) (contMDiff_twoForm_apply b X.contMDiff Y.contMDiff)

/- The value of `ev₁ a X` at `x` is `a x (X x)`, as a complex number. -/
theorem ev₁_apply (a : OneForm I (M := M)) (X : SmoothVectorField I (M := M)) (x : M) :
    (ev₁ a X).1 x = (a x (X x) : ℝ) := rfl

/- The value of `ev₂ b X Y` at `x` is `b x (X x) (Y x)`, as a complex number. -/
theorem ev₂_apply (b : TwoForm I (M := M)) (X Y : SmoothVectorField I (M := M)) (x : M) :
    (ev₂ b X Y).1 x = (b x (X x) (Y x) : ℝ) := rfl

/- The function `ev₁ a X` is equal to its complex conjugate. -/
theorem conj_ev₁ (a : OneForm I (M := M)) (X : SmoothVectorField I (M := M)) :
    Sm.conj (ev₁ a X) = ev₁ a X := Sm.conj_ofReal _ _

/- The derivative along a field of a real function regarded as an element of `Sm I M`. -/
theorem der_ofReal (Y : SmoothVectorField I (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (der Y (Sm.ofReal f hf)).1 x = ((along Y f x : ℝ) : ℂ) :=
  along_clm Complex.ofRealCLM ((hf x).mdifferentiableAt (by simp))

variable [CompleteSpace E]

/- The Lie bracket of two smooth vector fields, as a smooth vector field. -/
noncomputable def lieB (X Y : SmoothVectorField I (M := M)) : SmoothVectorField I (M := M) :=
  ⟨mlieBracket I X Y, fun x ↦ by
    have h1 : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := ‹IsManifold I ∞ M›
    have h2 : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (by simp)
    exact ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (X.contMDiff x) (Y.contMDiff x)
      (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)⟩

omit [IsManifold I ∞ M] [CompleteSpace E] in
/- If the vector `Z x` is a linear combination of the vectors `Y₀ x`, `Y₁ x` and `Y₂ x`, then the
derivative along `Z` at `x` is the same combination of the derivatives along `Y₀`, `Y₁` and `Y₂`. -/
theorem along_smul_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (x : M)
    (Y₀ Y₁ Y₂ Z : ∀ x : M, TangentSpace I x) (a b c : ℝ)
    (h : Z x = a • Y₀ x + b • Y₁ x + c • Y₂ x) :
    along Z f x = a • along Y₀ f x + b • along Y₁ f x + c • along Y₂ f x := by
  unfold along
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]

/- The value of `lieB X Y` is the Lie bracket of `X` and `Y`. -/
theorem lieB_apply (X Y : SmoothVectorField I (M := M)) (x : M) :
    lieB X Y x = mlieBracket I X Y x := rfl

variable [FiniteDimensional ℝ E] [T2Space M] {lam : OneForm I (M := M)}
  {dlam : TwoForm I (M := M)}

omit [CompleteSpace E] in
/- **Coordinates in a contact frame.** A tangent vector in terms of the Reeb vector and a contact
frame. -/
theorem eq_frame_combination (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    {R : ∀ x : M, TangentSpace I x} (hR : IsReebVectorField I lam dlam R) {W : Set M}
    {X₁ X₂ : SmoothVectorField I (M := M)} (hF : IsContactFrameOn lam dlam W X₁ X₂) {x : M}
    (hx : x ∈ W) (v : TangentSpace I x) :
    v = lam x v • R x + (dlam x v (X₂ x) / 2) • X₁ x + (dlam x (X₁ x) v / 2) • X₂ x := by
  have hs := apply_self_eq_zero hc.1 x
  have hw := apply_swap hc.1 x
  have a0 := (hR x).1
  have a1 := hF.ker₁ x hx
  have a2 := hF.ker₂ x hx
  have a3 := hF.apply_eq_two x hx
  have a4 := (hR x).2
  have a5 : dlam x (X₁ x) (R x) = 0 := by rw [hw, a4, neg_zero]
  have hfin : finrank ℝ (TangentSpace I x) = 3 := hE
  have hli : LinearIndependent ℝ ![R x, X₁ x, X₂ x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hg
    have g0 : g 0 = 0 := by
      have := congrArg (lam x) hg
      simpa [a0, a1, a2] using this
    have g1 : g 1 = 0 := by
      have := congrArg (fun z ↦ dlam x z (X₂ x)) hg
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a4, a3, hs, mul_zero,
        zero_add, add_zero, map_zero, zero_apply] at this
      linarith
    have g2 : g 2 = 0 := by
      have := congrArg (fun z ↦ dlam x (X₁ x) z) hg
      simp only [map_add, map_smul, smul_eq_mul, a5, a3, hs, mul_zero, zero_add, map_zero] at this
      linarith
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hfin])
  have hv : v ∈ Submodule.span ℝ (Set.range ![R x, X₁ x, X₂ x]) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨g, hg⟩ := hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have g0 : lam x v = g 0 := by
    rw [← hg]
    simp [a0, a1, a2]
  have g1 : dlam x v (X₂ x) / 2 = g 1 := by
    rw [← hg]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a4, a3, hs, mul_zero,
      zero_add, add_zero]
    ring
  have g2 : dlam x (X₁ x) v / 2 = g 2 := by
    rw [← hg]
    simp only [map_add, map_smul, smul_eq_mul, a5, a3, hs, mul_zero, zero_add]
    ring
  rw [g0, g1, g2, hg]

/- The ordered triple of fields `Rs`, `X₁`, `X₂`, used for a contact frame completed by its Reeb
field. -/
def frame3 (Rs X₁ X₂ : SmoothVectorField I (M := M)) : Fin 3 → SmoothVectorField I (M := M) :=
  ![Rs, X₁, X₂]

/- Smooth functions obtained by pairing the brackets of the three fields with the forms in the
contact frame coordinate formula. They give the structure functions on a contact frame domain in
dimension three when `Rs` is the Reeb field. -/
noncomputable def structC (lam : OneForm I (M := M)) (dlam : TwoForm I (M := M))
    (Rs X₁ X₂ : SmoothVectorField I (M := M)) (i j k : Fin 3) : Sm I M :=
  ![ev₁ lam (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j)),
    Sm.const I M (1 / 2) * ev₂ dlam (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j)) X₂,
    Sm.const I M (1 / 2) * ev₂ dlam X₁ (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j))] k

variable [I.Boundaryless]

/- The frame has the structure functions `structC`. -/
theorem hasStructure_frame3 (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    {Rs : SmoothVectorField I (M := M)} (hR : IsReebVectorField I lam dlam Rs) {W : Set M}
    {X₁ X₂ : SmoothVectorField I (M := M)} (hF : IsContactFrameOn lam dlam W X₁ X₂) :
    HasStructure (frame3 Rs X₁ X₂) (structC lam dlam Rs X₁ X₂) W := by
  intro i j f x hx
  have h1 : (der (frame3 Rs X₁ X₂ i) (der (frame3 Rs X₁ X₂ j) f)).1 x -
      (der (frame3 Rs X₁ X₂ j) (der (frame3 Rs X₁ X₂ i) f)).1 x =
      along (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j)) f.1 x :=
    along_along_sub f.2 (frame3 Rs X₁ X₂ i).contMDiff (frame3 Rs X₁ X₂ j).contMDiff x
  rw [h1, along_smul_add f.1 x Rs X₁ X₂ _ _ _ _
    (eq_frame_combination hE hc hR hF hx (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j) x)),
    Fin.sum_univ_three]
  simp only [structC, frame3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Sm.mul_apply, Sm.const_apply, ev₁_apply, ev₂_apply, der_apply, Complex.real_smul]
  push_cast
  ring

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
