/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StrictDeterminantIsomorphisms
public import MathlibExt.AlgebraicGeometry.DeterminantZeroUnits
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Alternating products for bounded complexes

In a commutative group the alternating product inverts the odd terms. It is multiplicative
on families with finite multiplicative support. For a commutative ring `R`, assume
`ProjectiveSources R`, so finite projective modules have invertible determinants. For a
bounded complex of such modules, the Picard class of its determinant and the scalar of
a cochain automorphism are the alternating products of the corresponding degreewise
classes and scalars. Zero terms contribute one.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open ProjectiveDeterminantModules Function
open scoped TensorProduct

variable {G : Type*} [CommGroup G]

/-- For an element of a commutative group and an integer degree, keep the element in even degree
and invert it in odd degree. -/
def signed (i : ℤ) (x : G) : G := if Even i then x else x⁻¹

@[simp] private lemma signed_one (i : ℤ) : signed i (1 : G) = 1 := by simp [signed]

private lemma signed_mul (i : ℤ) (x y : G) : signed i (x * y) = signed i x * signed i y := by
  unfold signed
  split <;> simp [mul_comm]

/-- The finite product of the signed terms of an integer-indexed family in a commutative group,
with value one for infinite multiplicative support. -/
def alternating (f : ℤ → G) : G := ∏ᶠ i, signed i (f i)

/-- For two integer-indexed families in a commutative group, each with finite
multiplicative support, the alternating product of their pointwise product is the
product of their alternating products. -/
lemma alternating_mul {f g : ℤ → G} (hf : HasFiniteMulSupport f) (hg : HasFiniteMulSupport g) :
    alternating (fun i => f i * g i) = alternating f * alternating g := by
  have aux (a : ℤ → G) (h : HasFiniteMulSupport a) : HasFiniteMulSupport fun i => signed i (a i) :=
    Set.Finite.subset h fun i hi he => hi (by simp [he])
  simp only [alternating, signed_mul, finprod_mul_distrib (aux _ hf) (aux _ hg)]

/-- If an integer-indexed family in a commutative group is one outside a finite set,
the alternating product of the products of consecutive terms is one. -/
lemma alternating_pairs {f : ℤ → G} (hf : HasFiniteMulSupport f) :
    alternating (fun i => f i * f (i + 1)) = 1 := by
  have ht : HasFiniteMulSupport fun i => f (i + 1) := by
    change Set.Finite ((fun i : ℤ => i + 1) ⁻¹' mulSupport f)
    exact Set.Finite.preimage (Equiv.addRight (1 : ℤ)).injective.injOn hf
  rw [alternating_mul hf ht]
  have h (i : ℤ) : signed i (f (i + 1)) = (signed (i + 1) (f (i + 1)))⁻¹ := by
    simp only [signed, Int.even_add_one]; split <;> simp_all
  unfold alternating
  simp_rw [h]
  rw [finprod_inv_distrib, show (∏ᶠ i, signed (i + 1) (f (i + 1))) = ∏ᶠ i, signed i (f i) from
    finprod_comp_equiv (f := fun i => signed i (f i)) (Equiv.addRight 1), mul_inv_cancel]

variable {R : Type} [CommRing R] (C : Complex R)

/-- Let `C` be a bounded complex of finite projectives over a commutative ring. If a family in
a commutative group is one wherever `C` vanishes, it has finite multiplicative support. -/
lemma finite_of_zero {f : ℤ → G} (h : ∀ i, IsZero (C.cochain.X i) → f i = 1) :
    HasFiniteMulSupport f :=
  (support_finite R C).subset fun i hi hz => hi (h i hz)

private lemma alternating_eq_list (f : ℤ → G) (h : ∀ i, IsZero (C.cochain.X i) → f i = 1) :
    alternating f = ((degrees R C).map fun i => signed i (f i)).prod := by
  unfold alternating degrees
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  intro hz
  exact hi (by simp [h i hz])

variable [D : ProjectiveSources R]

/-- Over a commutative ring `R` with `ProjectiveSources R`, the determinant of every finite
projective module is invertible. -/
lemma source_invertible (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : Module.Invertible R (determinantModule R M) :=
  D.invertible (ModuleCat.of R M) inferInstance inferInstance

attribute [local instance] source_invertible term_invertible tensorTerms_invertible
  determinantObject_invertible

/-- Over a commutative ring `R` with `ProjectiveSources R`, take the Picard class of the
determinant of a finite projective module. -/
def termClass (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : CommRing.Pic R := CommRing.Pic.mk R (determinantModule R M)

/-- Over a commutative ring `R` with `ProjectiveSources R`, the determinant of a finite
projective module that is a zero object represents the identity Picard class. -/
lemma termClass_zero (M : ModuleCat.{0} R) [Module.Finite R M] [Module.Projective R M]
    (h : IsZero M) : termClass (R := R) M = 1 :=
  CommRing.Pic.mk_eq_one_iff.mpr ⟨DeterminantZeroUnits.zeroEquiv R M h⟩

/-- Over a commutative ring `R` with `ProjectiveSources R`, the determinant class of a product
of two finite projective modules is the product of their determinant classes. -/
lemma termClass_prod (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] :
    termClass (R := R) (M × N) = termClass (R := R) M * termClass (R := R) N := by
  unfold termClass
  rw [← CommRing.Pic.mk_tensor]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨(wedgeEquiv R M N).symm⟩

private lemma term_class (i : ℤ) : CommRing.Pic.mk R (term R C i) =
    signed i (termClass (R := R) (C.cochain.X i)) := by
  have congr (A B : ModuleCat.{0} R) [Module.Invertible R A] [Module.Invertible R B]
      (h : A = B) : CommRing.Pic.mk R A = CommRing.Pic.mk R B := by subst B; rfl
  by_cases h : Even i
  · simp only [signed, h, ite_true]
    exact congr _ (ModuleCat.of R (determinantModule R (C.cochain.X i))) (by simp [term, h])
  · simp only [signed, h, ite_false, termClass, ← CommRing.Pic.mk_dual]
    exact congr _ (ModuleCat.of R (Module.Dual R (determinantModule R (C.cochain.X i))))
      (by simp [term, h])

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, the Picard class of its determinant is the alternating product of its
degreewise determinant classes. -/
lemma determinantClass_eq : CommRing.Pic.mk R (determinantObject R C) =
    alternating (fun i => termClass (R := R) (C.cochain.X i)) := by
  rw [alternating_eq_list C _ (fun i => termClass_zero _)]
  change CommRing.Pic.mk R (tensorTerms R C (degrees R C)) = _
  induction degrees R C with
  | nil => exact CommRing.Pic.mk_eq_one (R := R) (M := R)
  | cons i l ih =>
    change CommRing.Pic.mk R (term R C i ⊗[R] tensorTerms R C l) = _
    rw [CommRing.Pic.mk_tensor, term_class, ih, List.map_cons, List.prod_cons]

variable (e : C.cochain ≅ C.cochain)

/-- Evaluate a cochain automorphism of a bounded complex of finite projectives over a
commutative ring in degree `i` to obtain a linear automorphism. -/
def componentEquiv (i : ℤ) : C.cochain.X i ≃ₗ[R] C.cochain.X i :=
  ((HomologicalComplex.eval _ _ i).mapIso e).toLinearEquiv

/-- For a cochain automorphism of a bounded complex of finite projectives over a
commutative ring `R` with `ProjectiveSources R`, take its determinant scalar in degree
`i` before applying the sign. -/
def componentScalar (i : ℤ) : Rˣ :=
  lineScalar (determinantEquiv (componentEquiv C e i))

/-- For a cochain automorphism of a bounded complex of finite projectives over a commutative
ring `R` with `ProjectiveSources R`, the determinant scalar is one in each degree where the
module is zero. -/
lemma componentScalar_zero (i : ℤ) (h : IsZero (C.cochain.X i)) : componentScalar C e i = 1 := by
  have hs := ModuleCat.isZero_iff_subsingleton.mp h
  have eq : componentEquiv C e i =
      LinearEquiv.refl R (C.cochain.X i) := LinearEquiv.ext fun _ => Subsingleton.elim _ _
  rw [componentScalar, eq, determinantEquiv_refl, lineScalar_refl]

private lemma term_scalar (i : ℤ) (x : term R C i) :
    (termIso R C C e i).toLinearEquiv x = (signed i (componentScalar C e i)).val • x := by
  classical
  have aux {A B : ModuleCat.{0} R} (h : A = B) {hab : (A ≅ A) = (B ≅ B)} (f : B ≅ B)
      (u : Rˣ) (hf : ∀ y, f.toLinearEquiv y = u.val • y) (y : A) :
      (Eq.mpr hab f).toLinearEquiv y = u.val • y := by subst B; exact hf y
  let f := determinantEquiv (componentEquiv C e i)
  by_cases hi : Even i
  · simp only [termIso, hi, dite_true, signed, ite_true]
    exact aux (A := term R C i) (by simp [term, hi]) f.toModuleIso _ (lineScalar_apply f) x
  · simp only [termIso, hi, dite_false, signed, ite_false]
    refine aux (A := term R C i) (by simp [term, hi]) f.symm.dualMap.toModuleIso
      (lineScalar f)⁻¹ ?_ x
    intro y
    apply LinearMap.ext
    intro z
    change y (f.symm z) = _
    rw [lineScalar_apply f.symm, lineScalar_symm, map_smul]
    rfl

/-- For a cochain automorphism of a bounded complex of finite projectives over a
commutative ring `R` with `ProjectiveSources R`, take the unit acting on its determinant
by strict transport. -/
def character : Rˣ := lineScalar (determinantIso R C C e).toLinearEquiv

/-- For a cochain automorphism of a bounded complex of finite projectives over a commutative
ring `R` with `ProjectiveSources R`, the determinant character is the alternating product of the
degreewise determinant scalars. -/
lemma character_eq : character C e = alternating (componentScalar C e) := by
  rw [alternating_eq_list C _ (componentScalar_zero C e)]
  have ht (l : List ℤ) (x : tensorTerms R C l) :
      (tensorTermsIso R C C e l).toLinearEquiv x =
        ((l.map fun i => signed i (componentScalar C e i)).prod).val • x := by
    induction l with
    | nil => exact (one_smul R x).symm
    | cons i l ih =>
      change (tensorIso (termIso R C C e i) (tensorTermsIso R C C e l)).toLinearEquiv x = _
      change term R C i ⊗[R] tensorTerms R C l at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, hx, hy]
        exact (smul_add _ x y).symm
      | tmul x y =>
        change (termIso R C C e i).toLinearEquiv x ⊗ₜ[R]
          (tensorTermsIso R C C e l).toLinearEquiv y = _
        rw [term_scalar, ih, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          List.map_cons, List.prod_cons, Units.val_mul]
        exact (mul_smul _ _ (x ⊗ₜ[R] y)).symm
  apply lineScalar_eq
  intro x
  exact ht _ x

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
