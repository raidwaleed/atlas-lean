/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Coefficient-changing equivalences of completed internal tensors

The map is constructed on the actual balanced algebraic tensor, descended
through its radical quotient, and extended to the stock completion. Inner
covariance derives the right coefficient-action law. The source and target
coefficient and module universes are independent; no resulting tensor model,
inverse, norm equality, or radical-membership proof is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped CStarAlgebra RightActions TensorProduct BigOperators

namespace CStarModule.InternalTensorProduct

universe uB₁ uC₁ uB₂ uC₂ uE₁ uF₁ uE₂ uF₂ uI

variable {B₁ : Type uB₁} [NonUnitalCStarAlgebra B₁]
  [PartialOrder B₁ᵐᵒᵖ] [StarOrderedRing B₁ᵐᵒᵖ]
variable {C₁ : Type uC₁} [NonUnitalCStarAlgebra C₁]
  [PartialOrder C₁ᵐᵒᵖ] [StarOrderedRing C₁ᵐᵒᵖ]
variable {B₂ : Type uB₂} [NonUnitalCStarAlgebra B₂]
  [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ]
variable {C₂ : Type uC₂} [NonUnitalCStarAlgebra C₂]
  [PartialOrder C₂ᵐᵒᵖ] [StarOrderedRing C₂ᵐᵒᵖ]

variable {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [SMul B₁ᵐᵒᵖ E₁] [CStarModule B₁ᵐᵒᵖ E₁] [CompleteSpace E₁]
variable {F₁ : Type uF₁} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [SMul C₁ᵐᵒᵖ F₁] [CStarModule C₁ᵐᵒᵖ F₁] [CompleteSpace F₁]
variable {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [SMul B₂ᵐᵒᵖ E₂] [CStarModule B₂ᵐᵒᵖ E₂] [CompleteSpace E₂]
variable {F₂ : Type uF₂} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [SMul C₂ᵐᵒᵖ F₂] [CStarModule C₂ᵐᵒᵖ F₂] [CompleteSpace F₂]

variable (φ : B₁ →⋆ₙₐ[ℂ] CStarModule.AdjointableOperator.End B₂ E₂)
variable (ψ : C₁ →⋆ₙₐ[ℂ] CStarModule.AdjointableOperator.End C₂ F₂)
variable (σ₁ : B₁ ≃⋆ₐ[ℂ] C₁) (σ₂ : B₂ ≃⋆ₐ[ℂ] C₂)
variable (U₁ : E₁ ≃ₗ[ℂ] F₁) (U₂ : E₂ ≃ₗ[ℂ] F₂)
variable (hinner₁ : ∀ x y : E₁,
  CStarModule.rightInner (B := C₁) (U₁ x) (U₁ y) =
    σ₁ (CStarModule.rightInner (B := B₁) x y))
variable (hinner₂ : ∀ x y : E₂,
  CStarModule.rightInner (B := C₂) (U₂ x) (U₂ y) =
    σ₂ (CStarModule.rightInner (B := B₂) x y))
variable (hφ : ∀ (b : B₁) (y : E₂),
  U₂ (φ b y) = ψ (σ₁ b) (U₂ y))

attribute [local instance] radicalTensorNormedAddCommGroup radicalTensorNormedSpace
  radicalRightAction radicalTensorCStarModule completedCStarModule

/-! ## Balanced transport -/

private def balancedForward :
    BalancedTensor (E₁ := E₁) φ →ₗ[ℂ] CompletedTensor (E₁ := F₁) ψ :=
  (balancingSpan φ).liftQ (completedFromBalanced ψ ∘ₗ (balancingSpan ψ).mkQ ∘ₗ
    TensorProduct.map U₁.toLinearMap U₂.toLinearMap) <| Submodule.span_le.2 <| by
      rintro _ ⟨⟨x, b, y⟩, rfl⟩
      refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
      change completedPure ψ (U₁ (x <• b)) (U₂ y) = completedPure ψ (U₁ x) (U₂ (φ b y))
      rw [map_right_smul_of_map_rightInner σ₁ U₁ hinner₁, completedPure_balance, hφ]

/-! ## Inner covariance and radical descent -/

omit [StarOrderedRing B₁ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ] [CompleteSpace E₁] [CompleteSpace E₂] in
include hinner₂ in
private theorem rightInner_balancedForward (q r : BalancedTensor (E₁ := E₁) φ) :
    CStarModule.rightInner (B := C₂) (balancedForward φ ψ σ₁ U₁ U₂ hinner₁ hφ q)
        (balancedForward φ ψ σ₁ U₁ U₂ hinner₁ hφ r) =
      σ₂ (balancedInner φ q r) := by
  obtain ⟨z, rfl⟩ := (balancingSpan φ).mkQ_surjective q
  obtain ⟨w, rfl⟩ := (balancingSpan φ).mkQ_surjective r
  induction z using TensorProduct.inductionOn with
  | tmul x u =>
      induction w using TensorProduct.inductionOn with
      | tmul y v =>
          refine (rightInner_completedPure ψ (U₁ x) (U₁ y) (U₂ u) (U₂ v)).trans ?_
          rw [hinner₁, ← hφ, hinner₂]
          exact congrArg σ₂ (balancedInner_pure_pure φ x y u v).symm
      | add w w' hw hw' => simp only [map_add, rightInner_add_right, hw, hw']
  | add z z' hz hz' => simp only [map_add, rightInner_add_left, LinearMap.add_apply, hz, hz']

private def radicalForward :
    RadicalTensor (E₁ := E₁) φ →ₗᵢ[ℂ] CompletedTensor (E₁ := F₁) ψ where
  toLinearMap := (radicalSpace φ).liftQ (balancedForward φ ψ σ₁ U₁ U₂ hinner₁ hφ) fun q hq => by
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← sq_eq_zero_iff, ← norm_rightInner_self (B := C₂),
      rightInner_balancedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ,
      (mem_radicalSpace_iff φ q).1 hq, map_zero, norm_zero]
  norm_map' := norm_map_of_map_rightInner σ₂ _ (StarAlgEquiv.norm_map σ₂) fun q r => by
    obtain ⟨q, rfl⟩ := (radicalSpace φ).mkQ_surjective q
    obtain ⟨r, rfl⟩ := (radicalSpace φ).mkQ_surjective r
    exact (rightInner_balancedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ q r).trans
      (congrArg σ₂ (radicalInner_mkQ_mkQ φ q r).symm)

/-! ## Extension of the constructed radical isometries -/

private def completedForward :
    CompletedTensor (E₁ := E₁) φ →ₗᵢ[ℂ] CompletedTensor (E₁ := F₁) ψ :=
  (radicalForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).fromCompletion

private theorem completedForward_fromBalanced (q : BalancedTensor (E₁ := E₁) φ) :
    completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ (completedFromBalanced φ q) =
      balancedForward φ ψ σ₁ U₁ U₂ hinner₁ hφ q := by
  rw [completedForward, completedFromBalanced_apply, LinearIsometry.fromCompletion_apply_coe]
  rfl

private theorem completedForward_pure (x : E₁) (y : E₂) :
    completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ (completedPure φ x y) =
      completedPure ψ (U₁ x) (U₂ y) :=
  completedForward_fromBalanced φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ (balancedPure φ x y)

omit [StarOrderedRing B₁ᵐᵒᵖ] [StarOrderedRing C₁ᵐᵒᵖ] [CompleteSpace E₁] [CompleteSpace F₁] in
include hinner₁ in
private theorem symm_rightInner (x y : F₁) :
    CStarModule.rightInner (B := B₁) (U₁.symm x) (U₁.symm y) =
      σ₁.symm (CStarModule.rightInner (B := C₁) x y) := by
  rw [σ₁.eq_symm_apply, ← hinner₁, U₁.apply_symm_apply, U₁.apply_symm_apply]

omit [PartialOrder B₁ᵐᵒᵖ] [StarOrderedRing B₁ᵐᵒᵖ] [PartialOrder C₁ᵐᵒᵖ] [StarOrderedRing C₁ᵐᵒᵖ]
  [StarOrderedRing B₂ᵐᵒᵖ] [StarOrderedRing C₂ᵐᵒᵖ] [CompleteSpace E₂] [CompleteSpace F₂] in
include hφ in
private theorem symm_intertwines (c : C₁) (y : F₂) :
    U₂.symm (ψ c y) = φ (σ₁.symm c) (U₂.symm y) := by
  rw [U₂.symm_apply_eq, hφ, U₂.apply_symm_apply, σ₁.apply_symm_apply]

private def completedReverse :
    CompletedTensor (E₁ := F₁) ψ →ₗᵢ[ℂ] CompletedTensor (E₁ := E₁) φ :=
  completedForward ψ φ σ₁.symm σ₂.symm U₁.symm U₂.symm (symm_rightInner σ₁ U₁ hinner₁)
    (symm_rightInner σ₂ U₂ hinner₂) (symm_intertwines φ ψ σ₁ U₂ hφ)

private theorem reverse_forward_linear :
    (completedReverse φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toLinearMap.comp
        (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toLinearMap =
      LinearMap.id := by
  refine congrArg ContinuousLinearMap.toLinearMap (ContinuousLinearMap.ext_on
    (f := (completedReverse φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toContinuousLinearMap.comp
      (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toContinuousLinearMap)
    (g := .id ℂ _) (completedPure_dense_span φ) ?_)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  change completedReverse φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ
    (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ (completedPure φ x y)) =
      completedPure φ x y
  rw [completedForward_pure, completedReverse, completedForward_pure, U₁.symm_apply_apply,
    U₂.symm_apply_apply]

private theorem forward_reverse_linear :
    (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toLinearMap.comp
        (completedReverse φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ).toLinearMap =
      LinearMap.id :=
  reverse_forward_linear ψ φ σ₁.symm σ₂.symm U₁.symm U₂.symm (symm_rightInner σ₁ U₁ hinner₁)
    (symm_rightInner σ₂ U₂ hinner₂) (symm_intertwines φ ψ σ₁ U₂ hφ)

/-- Let B₁, B₂, C₁ and C₂ be possibly nonunital complex C-star algebras and E₁, E₂, F₁ and F₂
complete right Hilbert modules over their respective algebras. Let σ₁ and σ₂ be star algebra
equivalences of the corresponding coefficient algebras and U₁ and U₂ complex-linear
equivalences of the vector spaces that preserve the coefficient-valued inner products through
σ₁ and σ₂. Assume U₂ intertwines the two left coefficient representations through σ₁. Change
both coefficient algebras and tensor factors along inner-covariant complex linear equivalences
compatible with the left representations. The map and inverse are through balancing, the
radical and completion. -/
@[no_expose]
def completedSemilinearEquiv :
    letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) φ) :=
      radicalTensorNormedAddCommGroup φ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) φ) := radicalTensorNormedSpace φ;
    letI : NormedAddCommGroup (RadicalTensor (E₁ := F₁) ψ) :=
      radicalTensorNormedAddCommGroup ψ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := F₁) ψ) := radicalTensorNormedSpace ψ;
    CompletedTensor (E₁ := E₁) φ ≃ₗᵢ[ℂ]
      CompletedTensor (E₁ := F₁) ψ :=
  LinearIsometryEquiv.ofLinearIsometry
    (completedForward φ ψ σ₁ σ₂ U₁ U₂
      hinner₁ hinner₂ hφ)
    (completedReverse φ ψ σ₁ σ₂ U₁ U₂
      hinner₁ hinner₂ hφ).toLinearMap
    (forward_reverse_linear
      φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ)
    (reverse_forward_linear
      φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ)

/-! ## Pure and finite-sum characteristics -/

/-- Let B₁, B₂, C₁ and C₂ be possibly nonunital complex C-star algebras and E₁, E₂, F₁ and F₂
complete right Hilbert modules over their respective algebras. Let σ₁ and σ₂ be star algebra
equivalences of the corresponding coefficient algebras and U₁ and U₂ complex-linear
equivalences of the vector spaces that preserve the coefficient-valued inner products through
σ₁ and σ₂. Assume U₂ intertwines the two left coefficient representations through σ₁. The
coefficient-changing equivalence sends a pure tensor to the tensor of the two transported
vectors. -/
@[simp]
theorem completedSemilinearEquiv_pure (x : E₁) (y : E₂) :
    letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) φ) :=
      radicalTensorNormedAddCommGroup φ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) φ) := radicalTensorNormedSpace φ;
    letI : NormedAddCommGroup (RadicalTensor (E₁ := F₁) ψ) :=
      radicalTensorNormedAddCommGroup ψ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := F₁) ψ) := radicalTensorNormedSpace ψ;
    completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ
        (completedPure φ x y) =
      completedPure ψ (U₁ x) (U₂ y) :=
  completedForward_pure φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ x y

/-- Let B₁, B₂, C₁ and C₂ be possibly nonunital complex C-star algebras and E₁, E₂, F₁ and F₂
complete right Hilbert modules over their respective algebras. Let σ₁ and σ₂ be star algebra
equivalences of the corresponding coefficient algebras and U₁ and U₂ complex-linear
equivalences of the vector spaces that preserve the coefficient-valued inner products through
σ₁ and σ₂. Assume U₂ intertwines the two left coefficient representations through σ₁.
Transport computes termwise on a finite sum of pure tensors. -/
theorem completedSemilinearEquiv_sum_pure
    {I : Type uI} [Fintype I] (x : I → E₁) (y : I → E₂) :
    letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) φ) :=
      radicalTensorNormedAddCommGroup φ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) φ) := radicalTensorNormedSpace φ;
    letI : NormedAddCommGroup (RadicalTensor (E₁ := F₁) ψ) :=
      radicalTensorNormedAddCommGroup ψ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := F₁) ψ) := radicalTensorNormedSpace ψ;
    completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ
        (∑ i, completedPure φ (x i) (y i)) =
      ∑ i, completedPure ψ (U₁ (x i)) (U₂ (y i)) := by
  simp only [map_sum, completedSemilinearEquiv_pure]

/-! ## Completed coefficient-inner covariance -/

/-- Let B₁, B₂, C₁ and C₂ be possibly nonunital complex C-star algebras and E₁, E₂, F₁ and F₂
complete right Hilbert modules over their respective algebras. Let σ₁ and σ₂ be star algebra
equivalences of the corresponding coefficient algebras and U₁ and U₂ complex-linear
equivalences of the vector spaces that preserve the coefficient-valued inner products through
σ₁ and σ₂. Assume U₂ intertwines the two left coefficient representations through σ₁.
Transport intertwines the coefficient-valued inner product with the second coefficient-algebra
equivalence. -/
theorem completedSemilinearEquiv_rightInner
    (z w : CompletedTensor (E₁ := E₁) φ) :
    letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) φ) :=
      radicalTensorNormedAddCommGroup φ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) φ) := radicalTensorNormedSpace φ;
    letI : NormedAddCommGroup (RadicalTensor (E₁ := F₁) ψ) :=
      radicalTensorNormedAddCommGroup ψ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := F₁) ψ) := radicalTensorNormedSpace ψ;
    letI : SMul B₂ᵐᵒᵖ (RadicalTensor (E₁ := E₁) φ) := radicalRightAction φ;
    letI : SMul C₂ᵐᵒᵖ (RadicalTensor (E₁ := F₁) ψ) := radicalRightAction ψ;
    letI : CStarModule B₂ᵐᵒᵖ (CompletedTensor (E₁ := E₁) φ) := completedCStarModule φ;
    letI : CStarModule C₂ᵐᵒᵖ (CompletedTensor (E₁ := F₁) ψ) := completedCStarModule ψ;
    CStarModule.rightInner (B := C₂)
        (completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂
          hinner₁ hinner₂ hφ z)
        (completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂
          hinner₁ hinner₂ hφ w) =
      σ₂ (CStarModule.rightInner (B := B₂) z w) := by
  change CStarModule.rightInner (B := C₂)
      (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ z)
      (completedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ w) = _
  refine UniformSpace.Completion.induction_on₂ z w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun q r => ?_
  obtain ⟨q, rfl⟩ := (radicalSpace φ).mkQ_surjective q
  obtain ⟨r, rfl⟩ := (radicalSpace φ).mkQ_surjective r
  rw [← completedFromBalanced_apply, ← completedFromBalanced_apply,
    completedForward_fromBalanced, completedForward_fromBalanced,
    rightInner_balancedForward φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ, completedFromBalanced_inner]

/-- Let B₁, B₂, C₁ and C₂ be possibly nonunital complex C-star algebras and E₁, E₂, F₁ and F₂
complete right Hilbert modules over their respective algebras. Let σ₁ and σ₂ be star algebra
equivalences of the corresponding coefficient algebras and U₁ and U₂ complex-linear
equivalences of the vector spaces that preserve the coefficient-valued inner products through
σ₁ and σ₂. Assume U₂ intertwines the two left coefficient representations through σ₁. The
induced equivalence of completed internal tensor products sends right multiplication by b in
B₂ to right multiplication by σ₂(b) in C₂. -/
theorem completedSemilinearEquiv_right_smul
    (z : CompletedTensor (E₁ := E₁) φ) (b : B₂) :
    letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) φ) :=
      radicalTensorNormedAddCommGroup φ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) φ) := radicalTensorNormedSpace φ;
    letI : NormedAddCommGroup (RadicalTensor (E₁ := F₁) ψ) :=
      radicalTensorNormedAddCommGroup ψ;
    letI : NormedSpace ℂ (RadicalTensor (E₁ := F₁) ψ) := radicalTensorNormedSpace ψ;
    letI : SMul B₂ᵐᵒᵖ (RadicalTensor (E₁ := E₁) φ) := radicalRightAction φ;
    letI : SMul C₂ᵐᵒᵖ (RadicalTensor (E₁ := F₁) ψ) := radicalRightAction ψ;
    letI : CStarModule B₂ᵐᵒᵖ (CompletedTensor (E₁ := E₁) φ) := completedCStarModule φ;
    letI : CStarModule C₂ᵐᵒᵖ (CompletedTensor (E₁ := F₁) ψ) := completedCStarModule ψ;
    completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂
        hinner₁ hinner₂ hφ (z <• b) =
      completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂
        hinner₁ hinner₂ hφ z <• σ₂ b :=
  map_right_smul_of_map_rightInner σ₂
    (completedSemilinearEquiv φ ψ σ₁ σ₂ U₁ U₂ hinner₁ hinner₂ hφ)
    (completedSemilinearEquiv_rightInner φ ψ σ₁ σ₂ U₁ U₂
      hinner₁ hinner₂ hφ) z b

end CStarModule.InternalTensorProduct
