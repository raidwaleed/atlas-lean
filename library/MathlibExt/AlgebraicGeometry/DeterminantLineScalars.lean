/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProjectiveDeterminantSums
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Algebra.Exact.Basic

/-!
# Automorphisms of projective determinant lines

Let `M` be a finite projective module over a commutative ring `R`. There exists a finite
projective complement `K` with `M × K` free. For any such complement, the tensor product
of the two determinant modules is isomorphic to `R`. On any invertible `R`-module, every
linear automorphism acts by a unique unit.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open scoped TensorProduct

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A finite projective module over a commutative ring `R` whose product with the given
`R`-module `M` is free. -/
structure Completion (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  space : ModuleCat.{0} R
  [finite : Module.Finite R space]
  [projective : Module.Projective R space]
  [free : Module.Free R (M × space)]

attribute [instance] Completion.finite Completion.projective Completion.free

variable (R M) in
/-- For a finite projective module `M` over a commutative ring, choose a finite projective
complement whose product with `M` is free, using a split finite free cover. -/
def complete [Module.Finite R M] [Module.Projective R M] : Completion R M := by
  apply Classical.choice
  obtain ⟨n, q, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := ((LinearMap.exact_subtype_ker_map q).splitSurjectiveEquiv
    q.ker.subtype_injective ⟨i, hi⟩).val
  have hf : Module.Finite R (q.ker × M) := Module.Finite.of_surjective _ e.surjective
  have hp : Module.Projective R (q.ker × M) := Module.Projective.of_equiv e
  exact ⟨{
    space := ModuleCat.of R q.ker
    finite := Module.Finite.of_surjective (LinearMap.fst R q.ker M) LinearMap.fst_surjective
    projective := Module.Projective.of_split (LinearMap.inl R q.ker M)
      (LinearMap.fst R q.ker M) (by ext; simp)
    free := Module.Free.of_equiv (e.trans (LinearEquiv.prodComm R _ _)) }⟩

/-- For a finite projective module `M` over a commutative ring `R` and a finite
projective complement `K` with `M × K.space` free, identify the tensor product of their
determinants with `R`. -/
def Completion.trivialization [Module.Finite R M] [Module.Projective R M]
    (K : Completion R M) : determinantModule R M ⊗[R] determinantModule R K.space ≃ₗ[R] R := by
  apply Classical.choice
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨default⟩
  | inr h => exact ⟨wedgeEquiv R M K.space ≪≫ₗ volumeEquiv (Module.finBasis R (M × K.space))⟩

section Scalar

variable [Module.Invertible R M]

private lemma exists_scalar (e : M ≃ₗ[R] M) : ∃ u : Rˣ, ∀ x, e x = u.val • x := by
  obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective R M).2 e.toLinearMap
  obtain ⟨b, hb⟩ := (Module.Invertible.toModuleEnd_bijective R M).2 e.symm.toLinearMap
  have h : a * b = 1 := by
    apply (Module.Invertible.toModuleEnd_bijective R M).1
    rw [map_mul, ha, hb, map_one]
    ext m
    exact e.apply_symm_apply m
  exact ⟨⟨a, b, h, (mul_comm b a).trans h⟩, fun m => (DFunLike.congr_fun ha m).symm⟩

/-- For a linear automorphism of an invertible module over a commutative ring, choose a unit
acting by that automorphism. -/
def lineScalar (e : M ≃ₗ[R] M) : Rˣ := (exists_scalar e).choose

/-- A linear automorphism of an invertible module over a commutative ring acts on every element
by its scalar unit. -/
lemma lineScalar_apply (e : M ≃ₗ[R] M) (x : M) : e x = (lineScalar e).val • x :=
  (exists_scalar e).choose_spec x

/-- If a unit of a commutative ring acts on every element of an invertible module as the given
linear automorphism does, it equals the scalar of that automorphism. -/
lemma lineScalar_eq (e : M ≃ₗ[R] M) (u : Rˣ) (h : ∀ x, e x = u.val • x) : lineScalar e = u := by
  apply Units.ext
  apply (Module.Invertible.toModuleEnd_bijective R M).1
  exact LinearMap.ext fun x => (lineScalar_apply e x).symm.trans (h x)

/-- The identity of an invertible module over a commutative ring has scalar one. -/
@[simp] lemma lineScalar_refl : lineScalar (LinearEquiv.refl R M) = 1 :=
  lineScalar_eq _ _ fun x => (one_smul R x).symm

/-- Composition of linear automorphisms of an invertible module over a commutative ring
multiplies their scalars. -/
lemma lineScalar_trans (e f : M ≃ₗ[R] M) :
    lineScalar (e.trans f) = lineScalar e * lineScalar f := by
  apply lineScalar_eq
  intro x
  rw [LinearEquiv.trans_apply, lineScalar_apply e, map_smul, lineScalar_apply f, Units.val_mul,
    mul_smul]

/-- Inverting a linear automorphism of an invertible module over a commutative ring
inverts its scalar. -/
@[simp] lemma lineScalar_symm (e : M ≃ₗ[R] M) : lineScalar e.symm = (lineScalar e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← lineScalar_trans, LinearEquiv.symm_trans_self, lineScalar_refl]

/-- Transporting a linear automorphism across an isomorphism of invertible modules over a
commutative ring preserves its scalar. -/
lemma lineScalar_conj [Module.Invertible R N] (e : M ≃ₗ[R] N) (f : M ≃ₗ[R] M) :
    lineScalar (e.symm.trans (f.trans e)) = lineScalar f := by
  apply lineScalar_eq
  intro x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, lineScalar_apply f, map_smul,
    LinearEquiv.apply_symm_apply]

end Scalar

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
  [Module.Invertible R (determinantModule R M)] [Module.Invertible R (determinantModule R N)]
  [Module.Invertible R (determinantModule R (M × N))]

/-- Let two finite projective modules over a commutative ring have invertible determinants, and
suppose the determinant of their product is invertible. The determinant scalar of a product of
linear automorphisms is the product of their determinant scalars. -/
lemma lineScalar_prod (e : M ≃ₗ[R] M) (f : N ≃ₗ[R] N) :
    lineScalar (determinantEquiv (e.prodCongr f)) =
      lineScalar (determinantEquiv e) * lineScalar (determinantEquiv f) := by
  apply lineScalar_eq
  intro x
  obtain ⟨z, rfl⟩ := (wedgeEquiv R M N).surjective x
  rw [wedgeEquiv_apply]
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]
  | tmul x y =>
    rw [determinantEquiv_prod, lineScalar_apply (determinantEquiv e),
      lineScalar_apply (determinantEquiv f), ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_smul, map_smul, Units.val_mul, mul_smul]

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
