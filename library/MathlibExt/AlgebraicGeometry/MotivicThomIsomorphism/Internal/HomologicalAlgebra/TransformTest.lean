/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.CylinderTest

/-!
# Transformations of maps in a derived category, tested on a separating class

Let `G` be an additive endofunctor of an abelian category with a right adjoint `Φ` that keeps
acyclic complexes acyclic, and let `l : G I ⟶ I'` be a map of complexes with `I` and `I'`
K-injective. A map `f : K ⟶ I` gives `G f ≫ l : G K ⟶ I'`; this passes to maps in the derived
category (`transform`). If `transform l` is bijective on the members of a separating class, placed
in any degree, it is bijective on every complex (`transform_bijective`): it corresponds to
composition with the adjoint map `I ⟶ Φ I'`, which is then an isomorphism.

`HomologicalAlgebra/CylinderTest.lean` is the case where `l` is a projection. With `G` the tensor
product with the reduced free sheaf of a pointed scheme and `l` a multiplication by a fixed class,
this reduces statements about external products with that class from all pointed spaces to smooth
schemes.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open MathlibExt.DerivedAdjunction

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {G Φ : A ⥤ A} (adj : G ⊣ Φ) [G.Additive] [Φ.Additive]

section Transform
variable {I I' : CochainComplex A ℤ} [I.IsKInjective]
  (l : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ I')

/- The map induced by `G` and `l` on maps in the derived category. -/
noncomputable def transform {K : CochainComplex A ℤ} (u : Q.obj K ⟶ Q.obj I) :
    Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ Q.obj I' :=
  Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (exists_Q_map u).choose ≫ l)

/- On maps of complexes it is given by the expected formula. -/
lemma transform_Q {K : CochainComplex A ℤ} (f : K ⟶ I) :
    transform l (Q.map f) = Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ l) := by
  obtain ⟨H⟩ := homotopy_of_Q_map_eq (exists_Q_map (Q.map f)).choose_spec
  exact Q_map_eq_of_homotopy _ ((G.mapHomotopy H).compRight l)

end Transform

variable (hG : ∀ K : CochainComplex A ℤ, K.Acyclic →
  ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic)

include adj hG in
/- Taking adjoint maps passes to the derived category, for K-injective targets. -/
theorem exists_transpose (I' : CochainComplex A ℤ) [I'.IsKInjective] (K : CochainComplex A ℤ) :
    ∃ t : (Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ Q.obj I') →
        (Q.obj K ⟶ Q.obj ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I')),
      Function.Bijective t ∧
        ∀ h : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ I',
          t (Q.map h) = Q.map ((adjC adj).homEquiv K I' h) := by
  have := isKInjective_map adj hG I'
  choose r hr using fun v : Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
    Q.obj I' => exists_Q_map v
  have ht (h : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ I') :
      Q.map ((adjC adj).homEquiv K I' (r (Q.map h))) = Q.map ((adjC adj).homEquiv K I' h) := by
    obtain ⟨H⟩ := homotopy_of_Q_map_eq (hr (Q.map h))
    exact Q_map_eq_of_homotopy _ (transpose adj H)
  refine ⟨fun v => Q.map ((adjC adj).homEquiv K I' (r v)), ⟨fun v v' h => ?_, fun w => ?_⟩, ht⟩
  · obtain ⟨H⟩ := homotopy_of_Q_map_eq h
    have e := Q_map_eq_of_homotopy _ (transposeSymm adj H)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hr, hr] at e
    exact e
  · obtain ⟨m, rfl⟩ := exists_Q_map w
    refine ⟨Q.map (((adjC adj).homEquiv K I').symm m), ?_⟩
    change Q.map ((adjC adj).homEquiv K I' (r (Q.map _))) = Q.map m
    rw [ht, Equiv.apply_symm_apply]

variable (I I' : CochainComplex A ℤ) [I.IsKInjective] [I'.IsKInjective]
  (l : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ I')

include hG in
/- The transformation is bijective if and only if composition with the adjoint of `l` is. -/
private theorem transform_bijective_iff (K : CochainComplex A ℤ) :
    Function.Bijective (fun u : Q.obj K ⟶ Q.obj I => transform l u) ↔
      Function.Bijective (fun u : Q.obj K ⟶ Q.obj I =>
        u ≫ Q.map ((adjC adj).homEquiv I I' l)) := by
  obtain ⟨t, hb, ht⟩ := exists_transpose adj hG I' K
  have e : (fun u : Q.obj K ⟶ Q.obj I => u ≫ Q.map ((adjC adj).homEquiv I I' l)) =
      t ∘ fun u : Q.obj K ⟶ Q.obj I => transform l u := by
    funext u
    obtain ⟨f, rfl⟩ := exists_Q_map u
    change Q.map f ≫ _ = t (transform l (Q.map f))
    rw [transform_Q, ht, ← Functor.map_comp, Adjunction.homEquiv_naturality_left]
  rw [e, hb.of_comp_iff']

include adj hG in
/- **A transformation that is bijective on a separating class is bijective on all complexes.** -/
theorem transform_bijective {P : ObjectProperty A} (hP : P.IsSeparating)
    (h : ∀ X, P X → ∀ n : ℤ, Function.Bijective
      (fun u : Q.obj (atDegree n X) ⟶ Q.obj I => transform l u))
    (K : CochainComplex A ℤ) :
    Function.Bijective (fun u : Q.obj K ⟶ Q.obj I => transform l u) := by
  have hθ : IsIso (Q.map ((adjC adj).homEquiv I I' l)) :=
    isIso_of_separating hP _ fun X hX n =>
      (transform_bijective_iff adj hG I I' l _).1 (h X hX n)
  exact (transform_bijective_iff adj hG I I' l K).2
    (asIso (Q.map ((adjC adj).homEquiv I I' l))).homToEquiv.bijective

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
