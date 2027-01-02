/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SectionExtension
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Flat.Basic

/-!
# Linear relations after extending scalars

A linear family satisfies the relations among the canonical generators of a tensor product.
We use this for two embeddings: the inclusion of an extended ideal into a flat algebra, and
the presentation of a pushout ring as an extended module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped TensorProduct

universe u

variable {k R E : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup E] [Module k E]
    {M N : ModuleCat.{u} R}

private abbrev generators (k R E : Type u) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup E] [Module k E] : (ModuleCat.free R).obj E ⟶ ModuleCat.of R (R ⊗[k] E) :=
  ModuleCat.freeDesc (↾fun x => (1 : R) ⊗ₜ[k] x)

private theorem generators_surjective : Function.Surjective (generators k R E).hom := by
  intro x
  change R ⊗[k] E at x
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    refine ⟨r • ModuleCat.freeMk y, ?_⟩
    rw [map_smul]
    have h : (generators k R E).hom (ModuleCat.freeMk y) = (1 : R) ⊗ₜ[k] y :=
      ModuleCat.freeDesc_apply _ _
    rw [h]
    change r • ((1 : R) ⊗ₜ[k] y) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨z + w, map_add _ _ _⟩

private theorem on_generators (f : (ModuleCat.free R).obj E ⟶ M) (l : R ⊗[k] E →ₗ[R] M)
    (hf : ∀ x : E, l (1 ⊗ₜ[k] x) = f.hom (ModuleCat.freeMk x)) :
    generators k R E ≫ ModuleCat.ofHom l = f := by
  apply ModuleCat.free_hom_ext
  intro x
  change l ((generators k R E).hom (ModuleCat.freeMk x)) = _
  exact (congrArg l (ModuleCat.freeDesc_apply _ x)).trans (hf x)

/- A map that is additive and `k`-linear on the basis kills the relations of `M`. -/
theorem relations (f : (ModuleCat.free R).obj E ⟶ M) (l : R ⊗[k] E →ₗ[R] M)
    (hl : Function.Injective l) (hf : ∀ x : E, l (1 ⊗ₜ[k] x) = f.hom (ModuleCat.freeMk x))
    (g : (ModuleCat.free R).obj E ⟶ N)
    (hadd : ∀ x y : E, g.hom (ModuleCat.freeMk (x + y)) =
      g.hom (ModuleCat.freeMk x) + g.hom (ModuleCat.freeMk y))
    (hsmul : ∀ (r : k) (x : E), g.hom (ModuleCat.freeMk (r • x)) =
      algebraMap k R r • g.hom (ModuleCat.freeMk x))
    (z : (ModuleCat.free R).obj E) (hz : f.hom z = 0) : g.hom z = 0 := by
  let : Module k N := Module.compHom N (algebraMap k R)
  have : IsScalarTower k R N := IsScalarTower.of_compHom k R N
  let a : E →ₗ[k] N :=
    { toFun := fun x => g.hom (ModuleCat.freeMk x)
      map_add' := hadd
      map_smul' := hsmul }
  have h : (generators k R E).hom z = 0 := by
    apply hl
    rw [map_zero, ← hz, ← on_generators f l hf]
    rfl
  have he := on_generators g (a.liftBaseChange R) (fun x => a.liftBaseChange_one_tmul R x)
  rw [← he, ModuleCat.hom_comp, LinearMap.comp_apply, h, map_zero]

/- If `l` is surjective, the elements of `E` generate `M`. -/
theorem generates (f : (ModuleCat.free R).obj E ⟶ M) (l : R ⊗[k] E →ₗ[R] M)
    (hl : Function.Surjective l) (hf : ∀ x : E, l (1 ⊗ₜ[k] x) = f.hom (ModuleCat.freeMk x)) :
    Function.Surjective f.hom := by
  rw [← on_generators f l hf]
  exact hl.comp generators_surjective

/- The multiplication map from `R ⊗[k] I` to `R`. -/
def idealAction (R : Type u) [CommRing R] [Algebra k R] (I : Ideal k) : R ⊗[k] I →ₗ[R] R :=
  ((Algebra.linearMap k R).comp I.subtype).liftBaseChange R

/- For flat `R`, the multiplication map `R ⊗[k] I ⟶ R` is injective. -/
theorem idealAction_injective [Module.Flat k R] (I : Ideal k) :
    Function.Injective (idealAction R I) := by
  have h : ⇑(idealAction R I) = (TensorProduct.rid k R) ∘ (I.subtype.lTensor R) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul r x => simp [idealAction, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [h]
  exact (TensorProduct.rid k R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective)

section Pushout

variable {B S : Type u} [CommRing B] [CommRing S] [Algebra k B] [Algebra k S]
    [Algebra R S] [Algebra B S] [IsScalarTower k R S] [IsScalarTower k B S]

/- A pushout of rings `S` is `R ⊗[k] B`, as a module over `R`. -/
theorem pushout_generators (h : IsPushout (CommRingCat.ofHom (algebraMap k R))
    (CommRingCat.ofHom (algebraMap k B)) (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom (algebraMap B S))) :
    ∃ l : R ⊗[k] B →ₗ[R] S, Function.Bijective l ∧ ∀ x : B, l (1 ⊗ₜ[k] x) = algebraMap B S x := by
  have := CommRingCat.isPushout_iff_isPushout.mp h
  let e := Algebra.IsPushout.equiv k R B S
  exact ⟨e.toLinearMap, e.bijective, fun x => by simp [e, Algebra.IsPushout.equiv_tmul]⟩

end Pushout

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension
