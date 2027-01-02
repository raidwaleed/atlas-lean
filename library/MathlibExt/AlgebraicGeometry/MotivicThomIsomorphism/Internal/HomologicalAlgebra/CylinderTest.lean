/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.SeparatingTest
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction

/-!
# Invariance under an endofunctor with a right adjoint

Let `G` be an additive endofunctor of an abelian category with a right adjoint and a natural map
`τ` to the identity, and suppose that `G` keeps acyclic complexes acyclic. If composition with `τ`
is bijective on maps in the derived category from the members of a separating class, in every
degree, to a fixed object, then it is bijective on maps from every complex to that object
(`bijective_proj`).
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open MathlibExt.DerivedAdjunction

variable {A : Type*} [Category* A] [Abelian A]

section KInjective
variable [HasDerivedCategory A] {K I : CochainComplex A ℤ} [I.IsKInjective]

/- Maps to a K-injective complex in the derived category come from maps of complexes. -/
lemma exists_Q_map (u : Q.obj K ⟶ Q.obj I) : ∃ f : K ⟶ I, Q.map f = u := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) I).surjective
      ((quotientCompQhIso A).hom.app K ≫ u ≫ (quotientCompQhIso A).inv.app I)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨f, (cancel_epi ((quotientCompQhIso A).hom.app K)).1 ?_⟩
  have e := quotientCompQhIso_hom_naturality f
  rw [hg, Category.assoc, Category.assoc, Iso.inv_hom_id_app] at e
  exact e.symm.trans (congrArg _ (Category.comp_id u))

/- Maps to a K-injective complex that agree in the derived category are homotopic. -/
lemma homotopy_of_Q_map_eq {f g : K ⟶ I} (h : Q.map f = Q.map g) : Nonempty (Homotopy f g) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) I).injective ?_)⟩
  apply (cancel_mono ((quotientCompQhIso A).hom.app I)).1
  have e₁ := quotientCompQhIso_hom_naturality f
  have e₂ := quotientCompQhIso_hom_naturality g
  exact e₁.trans ((congrArg _ h).trans e₂.symm)

end KInjective

variable {G Φ : A ⥤ A} (adj : G ⊣ Φ) [G.Additive] [Φ.Additive]

/- A homotopy gives a homotopy of the adjoint maps. -/
noncomputable def transpose {K I : CochainComplex A ℤ}
    {h h' : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ I} (H : Homotopy h h') :
    Homotopy ((adjC adj).homEquiv K I h) ((adjC adj).homEquiv K I h') :=
  (Homotopy.ofEq (Adjunction.homEquiv_unit _ _ _ _)).trans
    (((Φ.mapHomotopy H).compLeft ((adjC adj).unit.app K)).trans
      (Homotopy.ofEq (Adjunction.homEquiv_unit _ _ _ _).symm))

/- A homotopy gives a homotopy of the adjoint maps, in the other direction. -/
noncomputable def transposeSymm {K I : CochainComplex A ℤ}
    {m m' : K ⟶ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I} (H : Homotopy m m') :
    Homotopy (((adjC adj).homEquiv K I).symm m) (((adjC adj).homEquiv K I).symm m') :=
  (Homotopy.ofEq (Adjunction.homEquiv_counit _ _ _ _)).trans
    (((G.mapHomotopy H).compRight ((adjC adj).counit.app I)).trans
      (Homotopy.ofEq (Adjunction.homEquiv_counit _ _ _ _).symm))

variable (hG : ∀ K : CochainComplex A ℤ, K.Acyclic →
  ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic)

include adj hG in
/- The right adjoint keeps K-injective complexes K-injective. -/
theorem isKInjective_map (I : CochainComplex A ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    obtain ⟨H⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero
      (((adjC adj).homEquiv K I).symm f) (hG K hK)
    refine ⟨(Homotopy.ofEq (((adjC adj).homEquiv K I).apply_symm_apply f).symm).trans
      ((transpose adj H).trans (Homotopy.ofEq ?_))⟩
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

omit [Φ.Additive] in
/- The projection of a complex, termwise. -/
@[simps]
def proj (τ : G ⟶ 𝟭 A) (K : CochainComplex A ℤ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K where
  f i := τ.app (K.X i)
  comm' i j _ := (τ.naturality (K.d i j)).symm

omit [Φ.Additive] in
lemma proj_natural (τ : G ⟶ 𝟭 A) {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ proj τ L = proj τ K ≫ f := by
  ext i
  exact τ.naturality (f.f i)

variable [HasDerivedCategory A] (τ : G ⟶ 𝟭 A)

include hG in
/- Composition with the projection is bijective if and only if composition with its adjoint is. -/
theorem bijective_iff (I : CochainComplex A ℤ) [I.IsKInjective] (K : CochainComplex A ℤ) :
    Function.Bijective (fun u : Q.obj K ⟶ Q.obj I => Q.map (proj τ K) ≫ u) ↔
      Function.Bijective (fun u : Q.obj K ⟶ Q.obj I =>
        u ≫ Q.map ((adjC adj).homEquiv I I (proj τ I))) := by
  have := isKInjective_map adj hG I
  choose r hr using fun v : Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
    Q.obj I => exists_Q_map v
  let t := fun v : Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ Q.obj I =>
    Q.map ((adjC adj).homEquiv K I (r v))
  have ht (h : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ I) :
      t (Q.map h) = Q.map ((adjC adj).homEquiv K I h) := by
    obtain ⟨H⟩ := homotopy_of_Q_map_eq (hr (Q.map h))
    exact Q_map_eq_of_homotopy _ (transpose adj H)
  have hb : Function.Bijective t := by
    constructor
    · intro v v' h
      obtain ⟨H⟩ := homotopy_of_Q_map_eq h
      have e := Q_map_eq_of_homotopy _ (transposeSymm adj H)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hr, hr] at e
      exact e
    · intro w
      obtain ⟨m, rfl⟩ := exists_Q_map w
      exact ⟨Q.map (((adjC adj).homEquiv K I).symm m), by rw [ht, Equiv.apply_symm_apply]⟩
  have e : (fun u : Q.obj K ⟶ Q.obj I => u ≫ Q.map ((adjC adj).homEquiv I I (proj τ I))) =
      t ∘ fun u : Q.obj K ⟶ Q.obj I => Q.map (proj τ K) ≫ u := by
    funext u
    obtain ⟨f, rfl⟩ := exists_Q_map u
    change Q.map f ≫ _ = t (Q.map (proj τ K) ≫ Q.map f)
    rw [← Functor.map_comp, ← Functor.map_comp, ht, ← proj_natural,
      Adjunction.homEquiv_naturality_left]
  rw [e, hb.of_comp_iff']

include adj hG in
/- **Invariance on a separating class gives invariance on all complexes.** -/
theorem bijective_proj {P : ObjectProperty A} (hP : P.IsSeparating) {M : DerivedCategory A}
    (I : CochainComplex A ℤ) [I.IsKInjective] (e : M ≅ Q.obj I)
    (h : ∀ X, P X → ∀ n : ℤ, Function.Bijective
      (fun u : Q.obj (atDegree n X) ⟶ M => Q.map (proj τ (atDegree n X)) ≫ u))
    (K : CochainComplex A ℤ) :
    Function.Bijective (fun u : Q.obj K ⟶ M => Q.map (proj τ K) ≫ u) := by
  have he (K : CochainComplex A ℤ) :
      Function.Bijective (fun u : Q.obj K ⟶ M => Q.map (proj τ K) ≫ u) ↔
        Function.Bijective (fun u : Q.obj K ⟶ Q.obj I => Q.map (proj τ K) ≫ u) := by
    have h₁ : (fun u : Q.obj K ⟶ M => Q.map (proj τ K) ≫ u) =
        (Iso.homToEquiv e).symm ∘ (fun u : Q.obj K ⟶ Q.obj I => Q.map (proj τ K) ≫ u) ∘
          Iso.homToEquiv e := by
      funext u
      simp
    rw [h₁, (Iso.homToEquiv e).symm.bijective.of_comp_iff',
      Function.Bijective.of_comp_iff _ (Iso.homToEquiv e).bijective]
  have hθ : IsIso (Q.map ((adjC adj).homEquiv I I (proj τ I))) :=
    isIso_of_separating hP _ fun X hX n =>
      (bijective_iff adj hG τ I _).1 ((he _).1 (h X hX n))
  refine (he K).2 ((bijective_iff adj hG τ I K).2 ?_)
  exact (asIso (Q.map ((adjC adj).homEquiv I I (proj τ I)))).homToEquiv.bijective

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
