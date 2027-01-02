/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedDeterminantCharacters
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant of a strict loop homotopic to the identity

Let `R` be a commutative ring with `ProjectiveSources R`. On a bounded complex of finite
projective `R`-modules, a cochain automorphism homotopic to the identity has determinant
character one. Complete each term to a finite free module. Extend the differential and
homotopy by zero, and the automorphism by the identity. Each determinant then factors as
the two adjacent edge determinants, which cancel in the signed product.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory ProjectiveDeterminantModules

attribute [local instance] source_invertible determinantObject_invertible

variable {R : Type} [CommRing R]

private lemma sylvester {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Free R M] [Module.Finite R N] [Module.Free R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    LinearMap.det (LinearMap.id + f ∘ₗ g) = LinearMap.det (LinearMap.id + g ∘ₗ f) := by
  nontriviality R
  let b := Module.finBasis R M
  let c := Module.finBasis R N
  rw [← LinearMap.det_toMatrix c, ← LinearMap.det_toMatrix b, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp c b c,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_add_mul_comm]

section Completion

variable {M : Type} [AddCommGroup M] [Module R M] [Module.Projective R M] [Module.Finite R M]

private lemma completed_scalar [ProjectiveSources R] (e : M ≃ₗ[R] M) (K : Completion R M) :
    (lineScalar (determinantEquiv e)).val =
      LinearMap.det (e.prodCongr (LinearEquiv.refl R K.space)).toLinearMap := by
  nontriviality R
  let f := e.prodCongr (LinearEquiv.refl R K.space)
  have h : lineScalar (determinantEquiv f) = lineScalar (determinantEquiv e) := by
    unfold f
    rw [lineScalar_prod, determinantEquiv_refl, lineScalar_refl, mul_one]
  rw [← h]
  apply (Module.Invertible.toModuleEnd_bijective R (determinantModule R (M × K.space))).injective
  apply LinearMap.ext
  intro x
  exact (lineScalar_apply (determinantEquiv f) x).symm.trans
    (determinantEquiv_apply_of_basis (Module.finBasis R (M × K.space)) f x)

end Completion

variable (C : Complex R)

private abbrev added (i : ℤ) := (complete R (C.cochain.X i)).space

private def extendZero {i j : ℤ} (f : C.cochain.X i ⟶ C.cochain.X j) :
    C.cochain.X i × added C i →ₗ[R] C.cochain.X j × added C j :=
  f.hom.prodMap 0

variable {e : C.cochain ≅ C.cochain} (H : Homotopy e.hom (𝟙 _))

private def edge (i j : ℤ) : R :=
  LinearMap.det (LinearMap.id + extendZero C (C.cochain.d i j) ∘ₗ extendZero C (H.hom j i))

variable [ProjectiveSources R]

private lemma component_factor (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (componentScalar C e j).val = edge C H i j * edge C H j k := by
  let d := extendZero C (C.cochain.d i j)
  let d' := extendZero C (C.cochain.d j k)
  let h := extendZero C (H.hom j i)
  let h' := extendZero C (H.hom k j)
  have hh := H.comm j
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel j k from hjk),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel i j from hij)] at hh
  have sq : d' ∘ₗ d = 0 := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.cochain.d_comp_d i j k)) x.1
    · rfl
  have fac : ((componentEquiv C e j).prodCongr (LinearEquiv.refl R (added C j))).toLinearMap =
      (LinearMap.id + h' ∘ₗ d') ∘ₗ (LinearMap.id + d ∘ₗ h) := by
    have hv : (h' ∘ₗ d') ∘ₗ (d ∘ₗ h) = 0 := by
      change h' ∘ₗ ((d' ∘ₗ d) ∘ₗ h) = 0
      rw [sq, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_add, LinearMap.comp_id, hv, add_zero]
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · change (e.hom.f j) x = x + (C.cochain.d i j) ((H.hom j i) x) +
        (H.hom k j) ((C.cochain.d j k) x)
      rw [hh]
      change (H.hom k j) ((C.cochain.d j k) x) + (C.cochain.d i j) ((H.hom j i) x) + x = _
      abel
    · change y = y + 0 + 0
      simp
  rw [componentScalar, completed_scalar _ (complete R (C.cochain.X j)), fac,
    LinearMap.det_comp, sylvester h' d', mul_comm]
  rfl

/-- Let `R` be a commutative ring with `ProjectiveSources R`. If a cochain automorphism of a
bounded complex of finite projective `R`-modules is homotopic to the identity, its determinant
character is one. -/
lemma character_of_homotopy (e : C.cochain ≅ C.cochain) (h : Homotopy e.hom (𝟙 _)) :
    character C e = 1 := by
  let a (i : ℤ) := edge C h (i - 1) i
  have eq (i : ℤ) : (componentScalar C e i).val = a i * a (i + 1) := by
    simp only [a, add_sub_cancel_right]
    exact component_factor C h _ _ _ (sub_add_cancel _ _) rfl
  have hu (i : ℤ) : IsUnit (a i) :=
    isUnit_of_mul_isUnit_left ((eq i) ▸ (componentScalar C e i).isUnit : IsUnit (a i * a (i + 1)))
  let u (i : ℤ) := (hu i).unit
  have hv (i : ℤ) : componentScalar C e i = u i * u (i + 1) := Units.ext (eq i)
  rw [character_eq, funext hv]
  apply alternating_pairs
  apply finite_of_zero C
  intro i hi
  apply Units.ext
  have hs := ModuleCat.isZero_iff_subsingleton.mp hi
  have hz : extendZero C (C.cochain.d (i - 1) i) = 0 := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (hs.elim _ _) rfl
  change edge C h (i - 1) i = 1
  rw [edge, hz, LinearMap.zero_comp, add_zero, LinearMap.det_id]

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
