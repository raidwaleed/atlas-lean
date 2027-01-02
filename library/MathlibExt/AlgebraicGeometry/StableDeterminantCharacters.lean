/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StableComplexLoops
public import MathlibExt.AlgebraicGeometry.HomotopyDeterminant

/-!
# Determinant classes and characters under stabilization

Let `R` be a commutative ring with `ProjectiveSources R`. The disk complex of any bounded
family of finite projective `R`-modules has trivial determinant class by adjacent cancellation.
For two bounded complexes of finite projective `R`-modules with isomorphic derived objects,
there exists an isomorphism of their determinant lines. Adjoining the identity on another
such complex preserves the determinant character of a cochain automorphism.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.Limits DerivedCategory ProjectiveDeterminantModules

attribute [local instance] HasDerivedCategory.standard source_invertible
  determinantObject_invertible

variable {R : Type} [CommRing R] [ProjectiveSources R] (A B : Complex R)

private lemma class_prod : CommRing.Pic.mk R (determinantObject R (A.prod B)) =
    CommRing.Pic.mk R (determinantObject R A) * CommRing.Pic.mk R (determinantObject R B) := by
  rw [determinantClass_eq, determinantClass_eq, determinantClass_eq,
    ← alternating_mul (finite_of_zero A (fun _ => termClass_zero _))
      (finite_of_zero B (fun _ => termClass_zero _))]
  exact congrArg alternating (funext fun i =>
    termClass_prod (R := R) (A.cochain.X i) (B.cochain.X i))

private lemma class_disk (F : Family R) :
    CommRing.Pic.mk R (determinantObject R F.disk) = 1 := by
  have hf : Function.HasFiniteMulSupport (fun i => termClass (R := R) (F.X i)) := by
    obtain ⟨a, b, h⟩ := F.bounded
    refine (Set.finite_Icc a b).subset ?_
    intro i hi
    by_contra hn
    rw [Set.mem_Icc] at hn
    exact hi (termClass_zero _ (h i (by omega)))
  rw [determinantClass_eq]
  exact (congrArg alternating (funext fun i =>
    termClass_prod (R := R) (F.X i) (F.X (i + 1)))).trans (alternating_pairs hf)

private lemma class_stabilize (h : IsZero B.obj) :
    CommRing.Pic.mk R (determinantObject R (A.prod B)) =
      CommRing.Pic.mk R (determinantObject R A) := by
  have he := CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨(determinantIso R B _ (B.diskIso h)).toLinearEquiv⟩
  rw [class_prod, he, class_disk, mul_one]

/-- Let `R` be a commutative ring with `ProjectiveSources R`. Given a derived isomorphism
between two bounded complexes of finite projective `R`-modules, there exists an isomorphism of
their determinant modules. -/
theorem nonempty_determinantIso (e : A.obj ≅ B.obj) :
    Nonempty (determinantObject R A ≅ determinantObject R B) := by
  obtain ⟨K, hK, a, _⟩ := A.stableComparison B e
  have h := CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨(determinantIso R _ _ a).toLinearEquiv⟩
  rw [class_stabilize _ _ hK, class_stabilize _ _ A.terms.disk_zero] at h
  exact (CommRing.Pic.mk_eq_mk_iff.mp h).map LinearEquiv.toModuleIso

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, the identity cochain automorphism has determinant character one. -/
lemma character_refl : character A (Iso.refl _) = 1 := by
  rw [character, determinantIso_refl]
  exact lineScalar_refl

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, the character of a composite of two cochain automorphisms is the product
of their characters. -/
lemma character_trans (a b : A.cochain ≅ A.cochain) :
    character A (a ≪≫ b) = character A a * character A b := by
  rw [character, determinantIso_trans]
  exact lineScalar_trans (determinantIso R A A a).toLinearEquiv
    (determinantIso R A A b).toLinearEquiv

omit [ProjectiveSources R] in
/-- For a cochain isomorphism between bounded complexes of finite projectives over a commutative
ring, the determinant isomorphism of its inverse is the inverse determinant isomorphism. -/
lemma determinantIso_symm (e : A.cochain ≅ B.cochain) :
    determinantIso R B A e.symm = (determinantIso R A B e).symm := by
  have h := determinantIso_trans (C := B) (D := A) (E := B) e.symm e
  rw [Iso.symm_self_id, determinantIso_refl] at h
  apply Iso.ext
  apply (cancel_mono (determinantIso R A B e).hom).mp
  rw [Iso.symm_hom, Iso.inv_hom_id]
  exact congrArg Iso.hom h.symm

/-- For bounded complexes of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, conjugating a cochain automorphism by a cochain isomorphism preserves its
determinant character. -/
lemma character_conj (e : A.cochain ≅ B.cochain) (a : A.cochain ≅ A.cochain) :
    character B (e.symm ≪≫ a ≪≫ e) = character A a := by
  rw [character, determinantIso_trans, determinantIso_trans, determinantIso_symm]
  exact lineScalar_conj (determinantIso R A B e).toLinearEquiv
    (determinantIso R A A a).toLinearEquiv

/-- For two bounded complexes of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, the character of a product of cochain automorphisms is the product of
their characters. -/
lemma character_prod (a : A.cochain ≅ A.cochain) (b : B.cochain ≅ B.cochain) :
    character (A.prod B) (Complex.prodIso a b) = character A a * character B b := by
  rw [character_eq, character_eq, character_eq,
    ← alternating_mul (finite_of_zero A (componentScalar_zero A a))
      (finite_of_zero B (componentScalar_zero B b))]
  exact congrArg alternating (funext fun i =>
    lineScalar_prod (componentEquiv A a i) (componentEquiv B b i))

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, two cochain automorphisms inducing the same derived morphism have equal
determinant characters. -/
lemma character_eq_of_map_eq (a b : A.cochain ≅ A.cochain) (h : Q.map a.hom = Q.map b.hom) :
    character A a = character A b := by
  have he : Q.map (a ≪≫ b.symm).hom = Q.map (𝟙 _) := by
    rw [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, h, ← Functor.map_comp, b.hom_inv_id]
  have ht := character_of_homotopy A _ (A.homotopyOfMapEq A _ _ he)
  apply mul_right_cancel (b := character A b.symm)
  rw [← character_trans, ← character_trans, ht, Iso.self_symm_id, character_refl]

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
