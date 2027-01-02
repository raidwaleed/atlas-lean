/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PerfectTorsionDeterminants
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The determinant of a perfect torsion complex is a unit

Let `C` be a cochain complex of modules over a commutative ring `R` with a torsion presentation:
finite bases of the terms, and a contracting homotopy `h` with `h ∘ h = 0` of the extension of `C`
to the total quotient ring of `R`. The torsion determinant is the determinant of `d + h` from the
odd part to the even part, for a bijection between the basis elements of odd and of even degree.

* `actualTorsionDeterminantUnit`: the torsion determinant is a unit of the total quotient ring.

The square of `d + h` is `d ∘ d + (d ∘ h + h ∘ d) + h ∘ h`, which is the identity. Since `d` and `h`
change the degree by one, `d + h` exchanges the odd part and the even part. So its matrix from the
odd part to the even part has a left inverse, its matrix from the even part to the odd part.
-/

@[expose] public section

open CategoryTheory CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.PerfectTorsionDeterminants

universe u

namespace MathlibExt.AlgebraicGeometry.HurwitzBranchModels

section

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{u} R) ℤ}
  (P : TorsionPresentation C)

-- The entries of the matrix of a map between two terms of the complex in the given bases.
private noncomputable def entry {p r : ℤ} (f : (totalComplex C).X p ⟶ (totalComplex C).X r)
    (i : {i // P.degree i = r}) (j : {j // P.degree j = p}) : TotalQuotient R :=
  (P.totalBasis r).repr (f.hom (P.totalBasis p j)) i

private theorem entry_zero {p r : ℤ} (i : {i // P.degree i = r}) (j : {j // P.degree j = p}) :
    entry P 0 i j = 0 := by
  simp [entry]

private theorem entry_add {p r : ℤ} (f g : (totalComplex C).X p ⟶ (totalComplex C).X r)
    (i : {i // P.degree i = r}) (j : {j // P.degree j = p}) :
    entry P (f + g) i j = entry P f i j + entry P g i j := by
  simp [entry]

-- The matrix of a composite is the product of the matrices.
private theorem entry_comp {p q r : ℤ} (f : (totalComplex C).X p ⟶ (totalComplex C).X q)
    (g : (totalComplex C).X q ⟶ (totalComplex C).X r) (i : {i // P.degree i = r})
    (j : {j // P.degree j = p}) :
    entry P (f ≫ g) i j = ∑ m : {m // P.degree m = q}, entry P g i m * entry P f m j := by
  have h := congrFun (congrFun (LinearMap.toMatrix_comp (P.totalBasis p) (P.totalBasis q)
    (P.totalBasis r) g.hom f.hom) i) j
  simp only [Matrix.mul_apply, LinearMap.toMatrix_apply] at h
  exact h

-- The product of the matrices of two families of maps between the terms, if the first family sends
-- the degree of `j` only to the degree `q`.
private theorem sum_entry_mul_entry
    (φ ψ : ∀ p q : ℤ, (totalComplex C).X p ⟶ (totalComplex C).X q) (i j : Fin P.size) (q : ℤ)
    (hφ : ∀ q' ≠ q, φ (P.degree j) q' = 0) :
    ∑ m, entry P (ψ (P.degree m) (P.degree i)) ⟨i, rfl⟩ ⟨m, rfl⟩ *
        entry P (φ (P.degree j) (P.degree m)) ⟨m, rfl⟩ ⟨j, rfl⟩ =
      entry P (φ (P.degree j) q ≫ ψ q (P.degree i)) ⟨i, rfl⟩ ⟨j, rfl⟩ := by
  rw [entry_comp, ← Fintype.sum_subtype_add_sum_subtype (fun m ↦ P.degree m = q),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {m // ¬ P.degree m = q})) fun m _ ↦ by
      rw [hφ _ m.2, entry_zero, mul_zero], add_zero]
  refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
  subst hm
  rfl

-- The homotopy as a family of maps between the terms, zero unless it lowers the degree by one.
private noncomputable def homotopyMap (p q : ℤ) : (totalComplex C).X p ⟶ (totalComplex C).X q :=
  if h : p + (-1 : ℤ) = q then P.homotopy.v p q h else 0

private theorem homotopyMap_of_ne {p q : ℤ} (h : p + (-1 : ℤ) ≠ q) : homotopyMap P p q = 0 :=
  dite_eq_right h

private theorem homotopyMap_comp_self (p r : ℤ) :
    homotopyMap P p (p + -1) ≫ homotopyMap P (p + -1) r = 0 := by
  by_cases h : p + -1 + -1 = r
  · subst h
    have h₁ := Cochain.congr_v P.square p (p + -1 + -1) (by lia)
    rw [Cochain.comp_v _ _ _ p (p + -1) (p + -1 + -1) rfl rfl, Cochain.zero_v] at h₁
    rwa [homotopyMap, homotopyMap, dite_eq_left rfl, dite_eq_left rfl]
  · rw [homotopyMap_of_ne P h, Limits.comp_zero]

private theorem homotopyMap_comp_d_add_d_comp_homotopyMap (p : ℤ) :
    homotopyMap P p (p + -1) ≫ (totalComplex C).d (p + -1) p +
      (totalComplex C).d p (p + 1) ≫ homotopyMap P (p + 1) p = 𝟙 _ := by
  have h := Cochain.congr_v P.contraction p p (add_zero p)
  rw [δ_v (-1) 0 (by lia) _ p p (add_zero p) (p + -1) (p + 1) (by lia) rfl, Cochain.ofHom_v] at h
  rw [homotopyMap, homotopyMap, dite_eq_left rfl, dite_eq_left (by lia)]
  simpa using h

-- The entries of the matrix of `d + h`.
private noncomputable def sumEntry (i j : Fin P.size) : TotalQuotient R :=
  differentialCoefficient P i j + homotopyCoefficient P i j

private theorem sumEntry_eq (i j : Fin P.size) : sumEntry P i j =
    entry P ((totalComplex C).d (P.degree j) (P.degree i)) ⟨i, rfl⟩ ⟨j, rfl⟩ +
      entry P (homotopyMap P (P.degree j) (P.degree i)) ⟨i, rfl⟩ ⟨j, rfl⟩ := by
  have h : homotopyCoefficient P i j =
      entry P (homotopyMap P (P.degree j) (P.degree i)) ⟨i, rfl⟩ ⟨j, rfl⟩ := by
    unfold homotopyCoefficient homotopyMap
    split_ifs
    · rfl
    · exact (entry_zero P _ _).symm
  exact congrArg (differentialCoefficient P i j + ·) h

-- The entries of `d ∘ h + h ∘ d` are those of the identity.
private theorem entry_contraction {p r : ℤ} (i : {i // P.degree i = r})
    (j : {j // P.degree j = p}) :
    entry P (homotopyMap P p (p + -1) ≫ (totalComplex C).d (p + -1) r) i j +
        entry P ((totalComplex C).d p (p + 1) ≫ homotopyMap P (p + 1) r) i j =
      if i.1 = j.1 then 1 else 0 := by
  by_cases h : r = p
  · subst h
    rw [← entry_add, homotopyMap_comp_d_add_d_comp_homotopyMap]
    simp [entry, Finsupp.single_apply, Subtype.ext_iff, eq_comm]
  · have h₁ : ¬ (ComplexShape.up ℤ).Rel (p + -1) r := by
      rw [ComplexShape.up_Rel]
      lia
    have h₂ : i.1 ≠ j.1 := fun hij ↦ h (i.2.symm.trans ((congrArg P.degree hij).trans j.2))
    rw [(totalComplex C).shape _ _ h₁, homotopyMap_of_ne P (by lia : p + 1 + -1 ≠ r),
      Limits.comp_zero, Limits.comp_zero, entry_zero, add_zero, ite_eq_right h₂]

-- The square of the matrix of `d + h` is the identity.
private theorem sum_sumEntry_mul_sumEntry (i j : Fin P.size) :
    ∑ m, sumEntry P i m * sumEntry P m j = if i = j then 1 else 0 := by
  have hd (q : ℤ) (hq : q ≠ P.degree j + 1) : (totalComplex C).d (P.degree j) q = 0 :=
    (totalComplex C).shape _ _ fun h ↦ hq h.symm
  have hh (q : ℤ) (hq : q ≠ P.degree j + -1) : homotopyMap P (P.degree j) q = 0 :=
    homotopyMap_of_ne P hq.symm
  have h₁ := sum_entry_mul_entry P (totalComplex C).d (totalComplex C).d i j _ hd
  have h₂ := sum_entry_mul_entry P (homotopyMap P) (totalComplex C).d i j _ hh
  have h₃ := sum_entry_mul_entry P (totalComplex C).d (homotopyMap P) i j _ hd
  have h₄ := sum_entry_mul_entry P (homotopyMap P) (homotopyMap P) i j _ hh
  rw [(totalComplex C).d_comp_d, entry_zero] at h₁
  rw [homotopyMap_comp_self, entry_zero] at h₄
  have h₅ (m : Fin P.size) := (congrArg₂ (· * ·) (sumEntry_eq P i m) (sumEntry_eq P m j)).trans
    ((add_mul _ _ _).trans (congrArg₂ (· + ·) (mul_add _ _ _) (mul_add _ _ _)))
  rw [Finset.sum_congr rfl fun m _ ↦ h₅ m, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h₁, h₂, h₃, h₄, zero_add, add_zero]
  exact entry_contraction P _ _

-- The map `d + h` exchanges the odd part and the even part.
private theorem sumEntry_eq_zero {i j : Fin P.size}
    (h : Even (P.degree i) ↔ Even (P.degree j)) : sumEntry P i j = 0 := by
  have h₁ : ¬ (ComplexShape.up ℤ).Rel (P.degree j) (P.degree i) := fun h₂ ↦ by
    rw [← (show P.degree j + 1 = P.degree i from h₂), Int.even_add_one] at h
    tauto
  have h₂ : P.degree j + -1 ≠ P.degree i := fun h₂ ↦ by
    rw [← h₂, ← sub_eq_add_neg, Int.even_sub_one] at h
    tauto
  rw [sumEntry_eq, (totalComplex C).shape _ _ h₁, homotopyMap_of_ne P h₂, entry_zero, add_zero]

end

/-- **The determinant of a perfect torsion complex is a unit.** Let `R` be a commutative ring and
`C` a cochain complex of `R`-modules with a torsion presentation `P`: a finite family of homogeneous
elements which gives a basis of every term of `C`, and a contracting homotopy `h` with `h ∘ h = 0`
of the extension of `C` to the total quotient ring of `R`. Let `e` be a bijection from the basis
elements of odd degree to those of even degree. Then the torsion determinant, the determinant of
`d + h` from the odd part to the even part in these bases, is a unit of the total quotient ring. -/
theorem actualTorsionDeterminantUnit (R : Type u) [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (P : TorsionPresentation C)
    (e : OddIndex P ≃ EvenIndex P) : IsUnit (torsionDeterminant P e) := by
  refine Matrix.isUnit_det_of_left_inverse (B := .of fun i j ↦ sumEntry P i (e j)) ?_
  ext i j
  have h := sum_sumEntry_mul_sumEntry P i j
  rw [← Fintype.sum_subtype_add_sum_subtype (fun m ↦ Even (P.degree m)),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {m // ¬ Even (P.degree m)})) fun m _ ↦ by
      rw [sumEntry_eq_zero P (iff_of_false (Int.not_even_iff_odd.2 i.2) m.2), zero_mul],
    add_zero, ← Equiv.sum_comp e fun m : EvenIndex P ↦ sumEntry P i m * sumEntry P m j] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h.trans (if_congr Subtype.ext_iff.symm rfl rfl)

end MathlibExt.AlgebraicGeometry.HurwitzBranchModels
