/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Factorizations.CM5a

/-!
# Enough injectives from a small conservative family of points

A sheaf embeds in a product of skyscrapers with injective stalk coefficients. This gives
bounded below complexes of injectives representing cohomologically bounded below objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w

section Product

variable {A : Type*} [Category* A] {I : Type u} {B : I → Type*} [∀ i, Category* (B i)]
    [HasProducts.{u} A] [∀ i, EnoughInjectives (B i)] (F : ∀ i, A ⥤ B i)
    [∀ i, (F i).PreservesMonomorphisms] {G : ∀ i, B i ⥤ A} (adj : ∀ i, F i ⊣ G i)

include adj in
private theorem enough_of_joint (h : JointlyFaithful F) : EnoughInjectives A where
  presentation M := by
    let J (i : I) := Injective.under ((F i).obj M)
    let ι (i : I) := Injective.ι ((F i).obj M)
    let V (i : I) := (G i).obj (J i)
    let f (i : I) : M ⟶ V i := (adj i).homEquiv M (J i) (ι i)
    have hv (i : I) : Injective (V i) := by
      have : (G i).PreservesInjectiveObjects :=
        Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (adj i)
      exact inferInstanceAs (Injective ((G i).obj (Injective.under ((F i).obj M))))
    refine ⟨⟨∏ᶜ V, inferInstance, Pi.lift f, ⟨?_⟩⟩⟩
    intro X a b e
    apply h.map_injective
    intro i
    have he := congrArg (fun t => t ≫ Pi.π V i) e
    simp only [Category.assoc, limit.lift_π, Fan.mk_π_app] at he
    rw [← cancel_mono (Injective.ι ((F i).obj M))]
    apply ((adj i).homEquiv X (J i)).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
    exact he

end Product

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- With enough points, sheaves of modules have enough injectives. -/
theorem enough {I : Type u} {p : I → J.Point.{u}}
    (h : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) :
    EnoughInjectives (SheafOfModules.{u} R) := by
  have hi : JointlyReflectIsomorphisms (fun i => stalk R (p i)) := by
    constructor
    intro M N f hf
    apply reflect_iso R h f
    rintro ⟨_, ⟨i⟩⟩
    exact hf i
  exact enough_of_joint (fun i => stalk R (p i)) (fun i => adj R (p i)) hi.jointlyFaithful

attribute [local instance] HasDerivedCategory.standard

/- A bounded below object of the derived category has a K-injective representative. -/
theorem bounded_injective {A : Type w} [Category* A] [Abelian A] [EnoughInjectives A]
    (M : DerivedCategory A) (n : ℤ) [M.IsGE n] :
    ∃ K : CochainComplex A ℤ, K.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj K ≅ M) := by
  obtain ⟨L, hl, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE M n
  obtain ⟨K, f, hf, hk, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L n
  exact ⟨K, CochainComplex.isKInjective_of_injective K n,
    ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫ e.symm⟩⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
