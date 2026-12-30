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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.UnitInterval

public import MathlibExt.Analysis.CStarAlgebra.ContinuousMap.Hom
import Mathlib.Topology.Path

/-!
# Point-norm homotopies of nonunital star-algebra homomorphisms

A homotopy is one nonunital star-algebra homomorphism into the algebra of
continuous paths, with its two endpoint actions fixed. No continuity of that
homomorphism is required as structure data: only each coefficient path is
continuous.

The predicate, reflexivity, symmetry, transitivity, precomposition and the
equivalence-relation statement need no analytic structure on the source: the
source (and the precomposition algebra) is any nonunital, not necessarily
associative, complex star algebra, and the target is any topological star
semiring with a continuous complex scalar action and continuous star. Point-norm
homotopy of nonunital complex C-star algebras is the special case in which the
source and target are C-star algebras (the path topology is then the norm
topology). Postcomposition and composition still use C-star structure on the
middle and target algebras, where it supplies the automatic continuity of the
postcomposed homomorphism; their source is again an arbitrary complex star
algebra. Endpoint evaluation keeps its C-star setting.
-/

@[expose] public section

open scoped CStarAlgebra

universe uA uB uC

namespace NonUnitalStarAlgHom

section Algebraic

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [Star A]
variable [NonUnitalNonAssocSemiring C] [DistribMulAction ℂ C] [Star C]
variable [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [IsTopologicalSemiring B]
  [DistribMulAction ℂ B] [ContinuousConstSMul ℂ B] [Star B] [ContinuousStar B]

/-- **Point-norm homotopy of star homomorphisms.** Let `A` be a nonunital, not necessarily
associative, complex star algebra and let `B` be a topological star semiring with a continuous
complex scalar action and continuous star. Two nonunital complex star homomorphisms `φ,ψ : A → B`
are homotopic when a path of such homomorphisms joins them and is continuous at every fixed element
of `A`. Point-norm homotopy of nonunital complex C*-algebras is the special case in which `A,B` are
C*-algebras, where continuity is norm-continuity. -/
def Homotopic (φ ψ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∃ F : A →⋆ₙₐ[ℂ] C(unitInterval, B),
    (∀ a, F a 0 = φ a) ∧ ∀ a, F a 1 = ψ a

namespace Homotopic

/-- A homomorphism as a constant homomorphism-valued path. -/
private def constantPathHom (φ : A →⋆ₙₐ[ℂ] B) :
    A →⋆ₙₐ[ℂ] C(unitInterval, B) where
  toFun a := ContinuousMap.const unitInterval (φ a)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_star' a := by
    ext t
    exact map_star φ a

/-- The path supplied by a homotopy at one coefficient. -/
private def coefficientPath
    {φ ψ : A →⋆ₙₐ[ℂ] B}
    (F : A →⋆ₙₐ[ℂ] C(unitInterval, B))
    (h0 : ∀ a, F a 0 = φ a) (h1 : ∀ a, F a 1 = ψ a) (a : A) :
    Path (φ a) (ψ a) where
  toContinuousMap := F a
  source' := h0 a
  target' := h1 a

@[simp]
private theorem coefficientPath_apply
    {φ ψ : A →⋆ₙₐ[ℂ] B}
    (F : A →⋆ₙₐ[ℂ] C(unitInterval, B))
    (h0 : ∀ a, F a 0 = φ a) (h1 : ∀ a, F a 1 = ψ a)
    (a : A) (t : unitInterval) :
    coefficientPath F h0 h1 a t = F a t :=
  rfl

/-- **Reflexivity of point-norm homotopy.** Let `A` be a nonunital complex star algebra and `B` a
topological star semiring with continuous complex scalar action and star (nonunital complex
C*-algebras `A,B` are the special case). Every nonunital complex star homomorphism `A → B` is
point-norm homotopic to itself. -/
theorem refl (φ : A →⋆ₙₐ[ℂ] B) : φ.Homotopic φ :=
  ⟨constantPathHom φ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Reverse the path belonging to a homotopy. -/
private def reversePathHom
    {φ ψ : A →⋆ₙₐ[ℂ] B}
    (F : A →⋆ₙₐ[ℂ] C(unitInterval, B))
    (h0 : ∀ a, F a 0 = φ a) (h1 : ∀ a, F a 1 = ψ a) :
    A →⋆ₙₐ[ℂ] C(unitInterval, B) where
  toFun a := (coefficientPath F h0 h1 a).symm.toContinuousMap
  map_zero' := by
    ext t
    simp [coefficientPath]
  map_add' a b := by
    ext t
    simp [coefficientPath]
  map_mul' a b := by
    ext t
    simp [coefficientPath]
  map_smul' z a := by
    ext t
    simp [coefficientPath]
  map_star' a := by
    ext t
    change (F (star a)) (unitInterval.symm t) =
      star ((F a) (unitInterval.symm t))
    rw [map_star F a]
    rfl

/-- **Symmetry of point-norm homotopy.** Let `A` be a nonunital complex star algebra and `B` a
topological star semiring with continuous complex scalar action and star (nonunital complex
C*-algebras `A,B` are the special case). If `φ,ψ : A → B` are point-norm homotopic nonunital
complex star homomorphisms, then `ψ` is homotopic to `φ`. -/
theorem symm {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ) :
    ψ.Homotopic φ := by
  obtain ⟨F, h0, h1⟩ := h
  refine ⟨reversePathHom F h0 h1, ?_, ?_⟩
  · intro a
    exact Path.source (coefficientPath F h0 h1 a).symm
  · intro a
    exact Path.target (coefficientPath F h0 h1 a).symm

/-- Concatenate two compatible homomorphism-valued paths. -/
private noncomputable def transPathHom
    {φ ψ χ : A →⋆ₙₐ[ℂ] B}
    (F : A →⋆ₙₐ[ℂ] C(unitInterval, B))
    (hF0 : ∀ a, F a 0 = φ a) (hF1 : ∀ a, F a 1 = ψ a)
    (K : A →⋆ₙₐ[ℂ] C(unitInterval, B))
    (hK0 : ∀ a, K a 0 = ψ a) (hK1 : ∀ a, K a 1 = χ a) :
    A →⋆ₙₐ[ℂ] C(unitInterval, B) where
  toFun a :=
    ((coefficientPath F hF0 hF1 a).trans
      (coefficientPath K hK0 hK1 a)).toContinuousMap
  map_zero' := by
    ext t
    simp [Path.trans_apply, coefficientPath]
  map_add' a b := by
    ext t
    simp [Path.trans_apply, coefficientPath]
    split_ifs <;> rfl
  map_mul' a b := by
    ext t
    simp [Path.trans_apply, coefficientPath]
    split_ifs <;> rfl
  map_smul' z a := by
    ext t
    simp [Path.trans_apply, coefficientPath]
  map_star' a := by
    ext t
    change
      ((coefficientPath F hF0 hF1 (star a)).trans
          (coefficientPath K hK0 hK1 (star a))) t =
        star (((coefficientPath F hF0 hF1 a).trans
          (coefficientPath K hK0 hK1 a)) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change (F (star a)) _ = star ((F a) _)
      rw [map_star F a]
      rfl
    · change (K (star a)) _ = star ((K a) _)
      rw [map_star K a]
      rfl

/-- **Transitivity of point-norm homotopy.** Let `A` be a nonunital complex star algebra and `B` a
topological star semiring with continuous complex scalar action and star (nonunital complex
C*-algebras `A,B` are the special case). For nonunital complex star homomorphisms
`φ,ψ,χ : A → B`, homotopies from `φ` to `ψ` and from `ψ` to `χ` give a homotopy from `φ` to `χ`. -/
theorem trans {φ ψ χ : A →⋆ₙₐ[ℂ] B}
    (hφψ : φ.Homotopic ψ) (hψχ : ψ.Homotopic χ) : φ.Homotopic χ := by
  obtain ⟨F, hF0, hF1⟩ := hφψ
  obtain ⟨K, hK0, hK1⟩ := hψχ
  refine ⟨transPathHom F hF0 hF1 K hK0 hK1, ?_, ?_⟩
  · intro a
    exact Path.source
      ((coefficientPath F hF0 hF1 a).trans (coefficientPath K hK0 hK1 a))
  · intro a
    exact Path.target
      ((coefficientPath F hF0 hF1 a).trans (coefficientPath K hK0 hK1 a))

/-- **Precomposition preserves point-norm homotopy.** Let `A,C` be nonunital complex star algebras
and `B` a topological star semiring with continuous complex scalar action and star (nonunital
complex C*-algebras `A,B,C` are the special case), and let all maps below be nonunital complex star
homomorphisms. If `φ,ψ : A → B` are point-norm homotopic and `η : C → A` is a nonunital complex star
homomorphism, then `φ ∘ η` and `ψ ∘ η` are point-norm homotopic. -/
theorem precomp {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ)
    (η : C →⋆ₙₐ[ℂ] A) : (φ.comp η).Homotopic (ψ.comp η) := by
  obtain ⟨F, h0, h1⟩ := h
  refine ⟨F.comp η, ?_, ?_⟩
  · intro c
    exact h0 (η c)
  · intro c
    exact h1 (η c)

/-- **Point-norm homotopy is an equivalence relation.** Let `A` be a nonunital complex star algebra
and `B` a topological star semiring with continuous complex scalar action and star (nonunital
complex C*-algebras `A,B` are the special case). Point-norm homotopy is an equivalence relation on
the nonunital complex star homomorphisms from `A` to `B`. -/
theorem equivalence (A : Type uA) (B : Type uB)
    [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [Star A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [IsTopologicalSemiring B]
    [DistribMulAction ℂ B] [ContinuousConstSMul ℂ B] [Star B] [ContinuousStar B] :
    Equivalence (Homotopic :
      (A →⋆ₙₐ[ℂ] B) → (A →⋆ₙₐ[ℂ] B) → Prop) :=
  { refl := fun φ ↦ NonUnitalStarAlgHom.Homotopic.refl φ
    symm := fun {φ ψ} h ↦
      NonUnitalStarAlgHom.Homotopic.symm (φ := φ) (ψ := ψ) h
    trans := fun {φ ψ χ} h₁ h₂ ↦
      NonUnitalStarAlgHom.Homotopic.trans
        (φ := φ) (ψ := ψ) (χ := χ) h₁ h₂ }

end Homotopic

end Algebraic

namespace Homotopic

section CStar

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [Star A]
variable [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- **Postcomposition preserves point-norm homotopy.** Let `A` be a nonunital complex star algebra
and `B,C` nonunital complex C*-algebras (the case where `A` is also a C*-algebra is the special
case), and let all maps below be nonunital complex star homomorphisms. If `φ,ψ : A → B` are
point-norm homotopic and `η : B → C` is a nonunital complex star homomorphism, then `η ∘ φ` and
`η ∘ ψ` are point-norm homotopic. -/
theorem postcomp {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ)
    (η : B →⋆ₙₐ[ℂ] C) : (η.comp φ).Homotopic (η.comp ψ) := by
  obtain ⟨F, h0, h1⟩ := h
  refine ⟨(ContinuousMap.compNonUnitalStarAlgHom unitInterval η).comp F, ?_, ?_⟩
  · intro a
    simpa only [NonUnitalStarAlgHom.comp_apply, ContinuousMap.compNonUnitalStarAlgHom_apply]
      using congrArg (fun b : B => η b) (h0 a)
  · intro a
    simpa only [NonUnitalStarAlgHom.comp_apply, ContinuousMap.compNonUnitalStarAlgHom_apply]
      using congrArg (fun b : B => η b) (h1 a)

/-- **Composition preserves point-norm homotopy.** Let `A` be a nonunital complex star algebra and
`B,C` nonunital complex C*-algebras (the case where `A` is also a C*-algebra is the special case),
and let all maps below be nonunital complex star homomorphisms. If `φ₀,φ₁ : A → B` are point-norm
homotopic and `ψ₀,ψ₁ : B → C` are point-norm homotopic, their composites `ψ₀ ∘ φ₀` and `ψ₁ ∘ φ₁`
are point-norm homotopic. -/
theorem comp
    {φ0 φ1 : A →⋆ₙₐ[ℂ] B} {ψ0 ψ1 : B →⋆ₙₐ[ℂ] C}
    (hφ : φ0.Homotopic φ1) (hψ : ψ0.Homotopic ψ1) :
    (ψ0.comp φ0).Homotopic (ψ1.comp φ1) :=
  (hφ.postcomp ψ0).trans (hψ.precomp φ1)

end CStar

end Homotopic

end NonUnitalStarAlgHom

namespace ContinuousMap

/-- **Endpoint evaluations are point-norm homotopic.** For a nonunital complex C*-algebra `A`,
evaluation at `0` and evaluation at `1` are point-norm homotopic nonunital complex star
homomorphisms from `C([0,1],A)` to `A`. -/
theorem evalZero_homotopic_evalOne
    (A : Type uA) [NonUnitalCStarAlgebra A] :
    (evalNonUnitalStarAlgHom (A := A) (0 : unitInterval)).Homotopic
      (evalNonUnitalStarAlgHom (A := A) (1 : unitInterval)) := by
  refine ⟨NonUnitalStarAlgHom.id ℂ C(unitInterval, A), ?_, ?_⟩
  · intro f
    rfl
  · intro f
    rfl

end ContinuousMap
