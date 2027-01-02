/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.SheafCylinder
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.MooreAdditive
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Invariance under cylinders, for complexes of simplicial sheaves of modules

Composition with a map `a` is bijective on maps to `M`: this property is unchanged under
isomorphisms and shifts. A simplicial object all of whose structure maps are isomorphisms has a
complex concentrated in degree `0`. The simplicial sheaf of a cylinder of simplicial presheaves is
the cylinder of the simplicial sheaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex DerivedCategory
open AlgebraicTopology

section Local
variable {𝒟 : Type*} [Category* 𝒟]

/- Composition with `a` is bijective on maps to `M`. -/
def Loc {X X' : 𝒟} (a : X' ⟶ X) (M : 𝒟) : Prop := Function.Bijective fun u : X ⟶ M => a ≫ u

variable {X X' Y Y' : 𝒟}

/- The property only depends on the arrow up to isomorphism. -/
lemma Loc.of_iso {a : X' ⟶ X} {b : Y' ⟶ Y} (i' : X' ≅ Y') (i : X ≅ Y) (e : a ≫ i.hom = i'.hom ≫ b)
    {M : 𝒟} (h : Loc a M) : Loc b M := by
  have e' : (fun u : Y ⟶ M => b ≫ u) =
      (i'.symm.homFromEquiv.symm ∘ fun u : X ⟶ M => a ≫ u) ∘ i.homFromEquiv.symm := by
    funext u
    change b ≫ u = i'.inv ≫ a ≫ i.hom ≫ u
    rw [reassoc_of% e, Iso.inv_hom_id_assoc]
  unfold Loc
  rw [e']
  exact (i'.symm.homFromEquiv.symm.bijective.comp h).comp i.homFromEquiv.symm.bijective

/- The property only depends on the target up to isomorphism. -/
lemma Loc.of_target {a : X' ⟶ X} {M N : 𝒟} (i : M ≅ N) (h : Loc a M) : Loc a N := by
  have e' : (fun u : X ⟶ N => a ≫ u) =
      (i.homToEquiv ∘ fun u : X ⟶ M => a ≫ u) ∘ i.homToEquiv.symm := by
    funext u
    change a ≫ u = (a ≫ u ≫ i.inv) ≫ i.hom
    simp
  unfold Loc
  rw [e']
  exact (i.homToEquiv.bijective.comp h).comp i.homToEquiv.symm.bijective

/- A fully faithful functor preserves the property. -/
lemma Loc.map {ℰ : Type*} [Category* ℰ] (E : 𝒟 ⥤ ℰ) [E.Full] [E.Faithful] {a : X' ⟶ X} {M : 𝒟}
    (h : Loc a M) : Loc (E.map a) (E.obj M) := by
  let j (Z : 𝒟) : (Z ⟶ M) ≃ (E.obj Z ⟶ E.obj M)
      := (Functor.FullyFaithful.ofFullyFaithful E).homEquiv
  have e' : (fun u : E.obj X ⟶ E.obj M => E.map a ≫ u) =
      (j X' ∘ fun u : X ⟶ M => a ≫ u) ∘ (j X).symm := by
    funext u
    obtain ⟨v, rfl⟩ := (j X).surjective u
    simp [j]
  unfold Loc
  rw [e']
  exact ((j X').bijective.comp h).comp (j X).symm.bijective

/- Shifting the arrow instead of the target. -/
lemma Loc.shift [HasShift 𝒟 ℤ] {a : X' ⟶ X} {M : 𝒟} (n m : ℤ) (hn : n + m = 0)
    (h : Loc a (M⟦n⟧)) : Loc (a⟦m⟧') M :=
  (h.map (shiftFunctor 𝒟 m)).of_target ((shiftFunctorCompIsoId 𝒟 n m hn).app M)

end Local

section Projection
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {G : A ⥤ A} [G.Additive]
  (τ : G ⟶ 𝟭 A) {M : DerivedCategory A}

/- Isomorphic complexes have equivalent projections. -/
lemma loc_proj_of_iso {K L : CochainComplex A ℤ} (i : K ≅ L) (h : Loc (Q.map (proj τ K)) M) :
    Loc (Q.map (proj τ L)) M := by
  refine h.of_iso (Q.mapIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso i)) (Q.mapIso i)
      ?_
  change Q.map _ ≫ Q.map i.hom = Q.map _ ≫ Q.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← proj_natural]
  rfl

/- The projection of a shifted complex. -/
lemma loc_proj_shift {K : CochainComplex A ℤ} (n m : ℤ) (hn : n + m = 0)
    (h : Loc (Q.map (proj τ K)) (M⟦n⟧)) : Loc (Q.map (proj τ (K⟦m⟧))) M := by
  let i := (G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso m
  have e₁ : i.hom.app K ≫ (proj τ K)⟦m⟧' = proj τ (K⟦m⟧) := by
    ext j
    simp [i, proj]
  refine (h.shift n m hn).of_iso (((Q.commShiftIso m).app _).symm ≪≫ Q.mapIso (i.app K).symm)
    ((Q.commShiftIso m).app K).symm ?_
  change (Q.map (proj τ K))⟦m⟧' ≫ (Q.commShiftIso m).inv.app K =
    ((Q.commShiftIso m).inv.app _ ≫ Q.map (i.inv.app K)) ≫ Q.map (proj τ (K⟦m⟧))
  rw [Category.assoc, ← Functor.map_comp, ← e₁, Iso.inv_hom_id_app_assoc]
  exact (Q.commShiftIso m).inv.naturality (proj τ K)

end Projection

section Constant
variable {A : Type*} [Category* A] [Abelian A] (Y : SimplicialObject A)
  (hY : ∀ {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m), IsIso (Y.map a))

include hY in
/- The normalized chains of a constant simplicial object vanish in positive degrees. -/
private lemma constant_zero (n : ℕ) : IsZero (((normalizedMooreComplex A).obj Y).X (n + 1)) := by
  have h₁ : NormalizedMooreComplex.objX Y (n + 1) ≤
      kernelSubobject (Y.δ (Fin.succ (0 : Fin (n + 1)))) := by
    rw [NormalizedMooreComplex.objX_add_one]
    exact Finset.inf_le (Finset.mem_univ (0 : Fin (n + 1)))
  have : IsIso (Y.δ (Fin.succ (0 : Fin (n + 1)))) := hY (SimplexCategory.δ _).op
  have h₂ : (NormalizedMooreComplex.objX Y (n + 1)).arrow = 0 := by
    apply (cancel_mono (Y.δ (Fin.succ (0 : Fin (n + 1))))).1
    rw [zero_comp, ← Subobject.ofLE_arrow h₁, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact IsZero.of_mono_eq_zero _ h₂

/- The normalized chains in degree `0`. -/
def mooreZero : ((normalizedMooreComplex A).obj Y).X 0 ≅ Y.obj (op (SimplexCategory.mk 0)) :=
  asIso (⊤ : Subobject (Y.obj (op (SimplexCategory.mk 0)))).arrow

include hY in
/- The complex of a constant simplicial object vanishes outside degree `0`. -/
lemma constant_support (i : ℤ) (hi : i ≠ 0) : IsZero ((simpComplex Y).X i) := by
  by_cases h : ∃ j : ℕ, (ComplexShape.embeddingUpIntLE 0).f j = i
  · obtain ⟨j, hj⟩ := h
    obtain _ | j := j
    · exact absurd (by simpa using hj.symm) hi
    · exact (constant_zero Y hY j).of_iso (((normalizedMooreComplex A).obj Y).extendXIso _ hj)
  · exact ((normalizedMooreComplex A).obj Y).isZero_extend_X _ _ fun j hj => h ⟨j, hj⟩

include hY in
/- The complex of a constant simplicial object is concentrated in degree `0`. -/
theorem constant_iso :
    Nonempty (simpComplex Y ≅ atDegree 0 (Y.obj (op (SimplexCategory.mk 0)))) := by
  have : (simpComplex Y).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => constant_support Y hY i (by omega)
  have : (simpComplex Y).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => constant_support Y hY i (by omega)
  obtain ⟨M, ⟨e⟩⟩ := CochainComplex.exists_iso_single (simpComplex Y) 0
  have h₀ : (ComplexShape.embeddingUpIntLE 0).f 0 = 0 := by simp
  let e₁ : (simpComplex Y).X 0 ≅ Y.obj (op (SimplexCategory.mk 0)) :=
    ((normalizedMooreComplex A).obj Y).extendXIso (ComplexShape.embeddingUpIntLE 0) h₀ ≪≫ mooreZero
        Y
  let e₂ : ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M).X 0 ≅ (simpComplex Y).X 0 :=
    (HomologicalComplex.eval A (ComplexShape.up ℤ) 0).mapIso e.symm
  let e₀ : M ≅ Y.obj (op (SimplexCategory.mk 0)) :=
    (singleObjXSelf (ComplexShape.up ℤ) 0 M).symm ≪≫ e₂ ≪≫ e₁
  exact ⟨e ≪≫ (HomologicalComplex.single A _ 0).mapIso e₀⟩

end Constant

section Sheaves
universe w

variable {C : Type*} [Category.{0} C] {T : C} {R : Type*} [Ring R]
  (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{w} R)] (t : ProductWith T)
  {X X' : SimplexCategoryᵒᵖ ⥤ Cᵒᵖ ⥤ ModuleCat.{w} R}

include t in
/- The simplicial sheaf of a cylinder is the cylinder of the simplicial sheaf. -/
theorem exists_simpIso (κ : ∀ n, (cylinder T).obj (X.obj n) ⟶ X'.obj n) (hκ : ∀ n, IsIso (κ n))
    (nat : ∀ {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m),
      (cylinder T).map (X.map a) ≫ κ m = κ n ≫ X'.map a)
    (p : X' ⟶ X) (hp : ∀ n, κ n ≫ p.app n = (cylinderProj T).app (X.obj n)) :
    ∃ s : ((SimplicialObject.whiskering _ _).obj (sheafCylinder.{w} T R J)).obj
        (X ⋙ presheafToSheaf J _ : SimplicialObject _) ≅ X' ⋙ presheafToSheaf J _,
      s.hom ≫ Functor.whiskerRight p (presheafToSheaf J _) =
        simpProj (sheafProj T R J) (X ⋙ presheafToSheaf J _) := by
  have hc := fun M => cylinderSheafify_isIso.{w} (R := R) J t M
  let c (n) : (presheafToSheaf J (ModuleCat.{w} R)).obj ((cylinder T).obj (X.obj n)) ≅
      (sheafCylinder.{w} T R J).obj ((presheafToSheaf J _).obj (X.obj n)) :=
    asIso ((cylinderSheafify T J).app (X.obj n))
  refine ⟨NatIso.ofComponents (fun n => (c n).symm ≪≫ (presheafToSheaf J _).mapIso (asIso (κ n)))
    (fun {n m} a => ?_), ?_⟩
  · have e := (cylinderSheafify T J).naturality (X.map a)
    apply (cancel_epi (c n).hom).1
    change (c n).hom ≫ (sheafCylinder T R J).map ((presheafToSheaf J _).map (X.map a)) ≫
      (c m).inv ≫ (presheafToSheaf J _).map (κ m) =
        (c n).hom ≫ ((c n).inv ≫ (presheafToSheaf J _).map (κ n)) ≫
          (presheafToSheaf J _).map (X'.map a)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← nat a, Functor.map_comp]
    have e' : (c n).hom ≫ (sheafCylinder T R J).map ((presheafToSheaf J _).map (X.map a)) =
        (presheafToSheaf J _).map ((cylinder T).map (X.map a)) ≫ (c m).hom := e.symm
    rw [reassoc_of% e', Iso.hom_inv_id_assoc]
  · apply NatTrans.ext
    funext n
    have e := cylinderSheafify_proj J (T := T) (X.obj n)
    change ((c n).inv ≫ (presheafToSheaf J _).map (κ n)) ≫ (presheafToSheaf J _).map (p.app n) =
      (sheafProj T R J).app _
    rw [Category.assoc, ← Functor.map_comp, hp]
    exact (Iso.inv_comp_eq (c n)).2 e.symm

end Sheaves

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
