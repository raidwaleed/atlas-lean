/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedProjectiveSums

/-!
# Bounded families of disks

Let `Z` be a bounded graded family of finite projective modules over a commutative ring.
Its disk complex has degree `i` term `Z i × Z (i+1)`. Its differential is projection followed
by inclusion. The reverse map contracts the complex, so it represents zero in the derived
category.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]

/-- An integer-indexed family of finite projective modules over a commutative ring for which
there exist integer bounds outside which all terms are zero. -/
structure Family (R : Type) [CommRing R] where
  X : ℤ → ModuleCat.{0} R
  bounded : ∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (X i)
  [finite : ∀ i, Module.Finite R (X i)]
  [projective : ∀ i, Module.Projective R (X i)]

attribute [instance] Family.finite Family.projective

/-- Forget the differentials in a bounded complex of finite projectives over a commutative ring
to obtain its bounded graded family of terms. -/
def Complex.terms (C : Complex R) : Family R where
  X := C.cochain.X
  bounded := C.bounded
  finite := C.finite
  projective := C.projective

namespace Family

variable (Z : Family R)

/-- The cochain complex of disks on a bounded graded family of finite projectives over a
commutative ring, with consecutive terms paired in each degree. -/
def diskCochain : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (Z.X i × Z.X (i + 1)))
    (fun i => ModuleCat.ofHom ((LinearMap.snd R (Z.X i) (Z.X (i + 1))).prod 0)) (fun _ => rfl)

/-- The bounded complex of finite projectives obtained by summing the disks of a bounded graded
family of finite projectives over a commutative ring. -/
def disk : Complex R where
  cochain := Z.diskCochain
  bounded := by
    obtain ⟨a, b, hz⟩ := Z.bounded
    refine ⟨a - 1, b, fun i hi => ?_⟩
    have := ModuleCat.isZero_iff_subsingleton.mp (hz i (by omega))
    have := ModuleCat.isZero_iff_subsingleton.mp (hz (i + 1) (by omega))
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton
      (Z.X i × Z.X (i + 1))))
  finite i := inferInstanceAs (Module.Finite R (Z.X i × Z.X (i + 1)))
  projective i := inferInstanceAs (Module.Projective R (Z.X i × Z.X (i + 1)))

/-- For a bounded graded family of finite projectives over a commutative ring, the disk
differential sends the second component to the first component in the next degree and sets the
new second component to zero. -/
lemma d_apply (i : ℤ) (x : Z.disk.cochain.X i) :
    Z.disk.cochain.d i (i + 1) x = (x.2, (0 : Z.X (i + 1 + 1))) := by
  unfold disk diskCochain
  simp only [CochainComplex.of, CochainComplex.of_d]
  rfl

/-- For a bounded graded family of finite projectives over a commutative ring, the contracting
map from disk degree `i + 1` to degree `i` sends `(x, y)` to `(0, x)`. -/
def back (i : ℤ) : Z.disk.cochain.X (i + 1) ⟶ Z.disk.cochain.X i :=
  ModuleCat.ofHom ((0 : (Z.X (i + 1) × Z.X (i + 1 + 1)) →ₗ[R] Z.X i).prod
    (LinearMap.fst R _ _))

private lemma contraction_step (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    Z.disk.cochain.d j (j + 1) ≫ Z.back j +
      (show Z.disk.cochain.X j ⟶ Z.disk.cochain.X i from h ▸ Z.back i) ≫
        Z.disk.cochain.d i j = 𝟙 _ := by
  change i + 1 = j at h
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Z.back (i + 1) (Z.disk.cochain.d (i + 1) (i + 1 + 1) x) +
    Z.disk.cochain.d i (i + 1) (Z.back i x) = x
  rw [d_apply, d_apply]
  change ((0 : Z.X (i + 1)), x.2) + (x.1, (0 : Z.X (i + 1 + 1))) = x
  simp
  rfl

/-- The disk complex on a bounded family of finite projective modules over a commutative ring
represents zero in the derived category. -/
lemma disk_zero : IsZero Z.disk.obj := by
  let f : ∀ i j, (ComplexShape.up ℤ).Rel j i → (Z.disk.cochain.X i ⟶ Z.disk.cochain.X j) :=
    fun i j h => by change j + 1 = i at h; subst i; exact Z.back j
  have eq : Homotopy.nullHomotopicMap' f = 𝟙 Z.disk.cochain := by
    apply HomologicalComplex.Hom.ext
    funext i
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (i - 1) i from
      sub_add_cancel _ _) (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)]
    exact Z.contraction_step (i - 1) i (sub_add_cancel _ _)
  have hh := Q_map_eq_of_homotopy (ModuleCat.{0} R) (Homotopy.nullHomotopy' f)
  rw [eq, CategoryTheory.Functor.map_id, Functor.map_zero] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh

end Family

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
