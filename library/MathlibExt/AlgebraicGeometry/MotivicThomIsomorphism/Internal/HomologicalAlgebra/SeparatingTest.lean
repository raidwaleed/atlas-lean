/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Generator.Basic

/-!
# Isomorphisms in a derived category, tested on a separating class

A map of the derived category of an abelian category is an isomorphism if composition with it is
bijective on maps from the members of a separating class, placed in any single degree.

## Map of the proof: part 1 of 5

The proof of the motivic Thom isomorphism (`native_general_thom_isomorphism`) comes in five parts,
each resting on the ones before it. The map of the whole proof is at the top of
`MotivicThomIsomorphism.lean`, in part 5. In brackets are the chapters of that map to which most of
each part belongs.

1. General tools, products of finite correspondences, and the reduction of the theorem to suspension
   by the affine spheres `T_d = 𝔸^d / (𝔸^d - 0)` (1, A, C).
2. Products of Nisnevich sheaves and of motivic complexes, and cohomology on the Nisnevich site (B,
   D, and the start of 3 and 6).
3. Homotopy invariant presheaves with transfers near a point: universal divisors, tools for excision
   on the line, and what follows from excision (3, and much of 4 and 5).
4. Excision on the line, homotopy invariance, and the step from suspension to cancellation (the rest
   of 4 and 5, then 6, 2 and the start of 7).
5. Cancellation, and the theorem (7, 8, 9).

This file opens part 1. The files named below are in `MotivicThomIsomorphism/Internal/`.

*What part 1 proves.*

- *The reduction.* Multiplication by a Thom class is an isomorphism on motivic cohomology
  (`of_integral_test`, in `BundleReduction/Reduction.lean`), given three inputs: the Mayer-Vietoris
  sequences of two opens, with which the action of the class commutes; that `H^{0,0}(Y; ℤ) = ℤ` for
  `Y` smooth and irreducible; and that suspension by `T_d` is bijective. The first two are proved
  here (`pieceSquare_exists`, `boundary_compatible`, `weightZeroEquiv`), the third in parts 4 and 5.
- *Finite correspondences.* Over a perfect field the external product of two closed subsets, taken
  with multiplicity one, has multiplicity one (`IsFund.external`). So external products of finite
  correspondences are associative (`externalCycles_assoc`).
- *General tools.* Functors of two variables on derived categories, compared with total complexes
  (`TensorModel`); cylinders of sheaves; exact sequences of reduced complexes for two subspaces that
  cover a space (`coveringSquare`); and the test in this file (`isIso_of_separating`).

*What it takes from earlier parts.* Nothing.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
open DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {P : ObjectProperty A}

/- The complex with one object, in degree `n`. -/
noncomputable abbrev atDegree (n : ℤ) (G : A) : CochainComplex A ℤ :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj G

/- A complex that receives only zero maps from a separating class, in all degrees, is acyclic. -/
private theorem acyclic_of_separating (hP : P.IsSeparating) (K : CochainComplex A ℤ)
    (h : ∀ G, P G → ∀ (n : ℤ) (v : Q.obj (atDegree n G) ⟶ Q.obj K), v = 0) : K.Acyclic := by
  intro n
  rw [exactAt_iff_isZero_homology]
  suffices hπ : K.homologyπ n = 0 from (IsZero.iff_id_eq_zero _).2
    ((cancel_epi (K.homologyπ n)).1 (by rw [hπ, zero_comp, zero_comp]))
  refine hP _ _ fun G hG g => ?_
  let φ : atDegree n G ⟶ K := mkHomFromSingle (g ≫ K.iCycles n) (fun j _ => by
    rw [Category.assoc, K.iCycles_d, comp_zero])
  have h₁ : homologyMap φ n = 0 := by
    have e := (homologyFunctorFactors A n).hom.naturality φ
    have z : Q.map φ = 0 := h G hG n _
    have z' : (Q ⋙ homologyFunctor A n).map φ = 0 := by
      rw [Functor.comp_map, z, Functor.map_zero]
    rw [z', zero_comp] at e
    have e' : (homologyFunctorFactors A n).hom.app (atDegree n G) ≫ homologyMap φ n = 0 := e.symm
    exact (cancel_epi _).1 (e'.trans comp_zero.symm)
  have h₂ : (singleObjCyclesSelfIso (ComplexShape.up ℤ) n G).inv ≫ cyclesMap φ n = g := by
    apply (cancel_mono (K.iCycles n)).1
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
    simp [φ]
  rw [comp_zero, ← h₂, Category.assoc, ← homologyπ_naturality, h₁, comp_zero, comp_zero]

/- **Isomorphisms are detected by a separating class.** -/
theorem isIso_of_separating (hP : P.IsSeparating) {K M : DerivedCategory A} (θ : K ⟶ M)
    (h : ∀ G, P G → ∀ n : ℤ, Function.Bijective
      (fun u : Q.obj (atDegree n G) ⟶ K => u ≫ θ)) : IsIso θ := by
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle θ
  obtain ⟨C₀, ⟨e⟩⟩ : ∃ C₀, Nonempty (Q.obj C₀ ≅ C) := ⟨_, ⟨Q.objObjPreimageIso C⟩⟩
  have hz : ∀ G, P G → ∀ (n : ℤ) (v : Q.obj (atDegree n G) ⟶ C), v = 0 := by
    intro G hG n v
    have h₁ : v ≫ δ = 0 := by
      let s : Q.obj (atDegree n G) ≅ (Q.obj (atDegree (n + 1) G))⟦(1 : ℤ)⟧ :=
        Q.mapIso (((CochainComplex.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).symm.app G) ≪≫
          (Q.commShiftIso (1 : ℤ)).app _
      obtain ⟨w, hw⟩ := (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_surjective (s.inv ≫ v ≫ δ)
      have h₂ : w ≫ θ = 0 := by
        apply (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_injective
        have hd : δ ≫ θ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
        rw [Functor.map_comp, hw, Category.assoc, Category.assoc, hd, comp_zero, comp_zero,
          Functor.map_zero]
      have h₃ : w = 0 := (h G hG (n + 1)).1 (h₂.trans zero_comp.symm)
      rw [h₃, Functor.map_zero] at hw
      exact (cancel_epi s.inv).1 (hw.symm.trans comp_zero.symm)
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₃ _ hT v h₁
    obtain ⟨u, rfl⟩ := (h G hG n).2 w
    have hd : θ ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hw' : v = (u ≫ θ) ≫ g := hw
    rw [hw', Category.assoc, hd, comp_zero]
  have hC : C₀.Acyclic := acyclic_of_separating hP C₀ fun G hG n v =>
    (cancel_mono e.hom).1 ((hz G hG n _).trans zero_comp.symm)
  have hC' : IsZero C
      := ((MathlibExt.RightDerivedKInjective.isZero_Q_obj_iff C₀).2 hC).of_iso e.symm
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC'

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
