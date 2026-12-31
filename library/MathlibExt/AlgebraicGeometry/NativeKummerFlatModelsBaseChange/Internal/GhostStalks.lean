/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldExtensionGhostComparison
public import MathlibExt.AlgebraicGeometry.GeometricGhostMap
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictStalks

/-!
# Kummer maps of geometric characteristic monoids

The geometric characteristic monoid of a log scheme is the quotient of the stalk of its log
structure by the units. So the map of geometric characteristic monoids of a log morphism is
Kummer if the map of stalks is Kummer up to units. This may be checked after an extension of
the separably closed field of the geometric point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry
open GeometricLogGhosts BasicLogGeometricGhosts
open WantedExt.AlgebraicGeometry.BasicLogGhostNormalizations

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

/- A homomorphism of monoids that becomes Kummer after killing the units. -/
structure IsKummerModUnits {N M : Type*} [CommMonoid N] [CommMonoid M] (g : N →* M) : Prop where
  inj : ∀ (n₁ n₂ : N) (u : Mˣ), g n₁ = g n₂ * u → ∃ v : Nˣ, n₁ = n₂ * v
  exists_pow : ∀ m : M, ∃ k : ℕ, 0 < k ∧ ∃ (n : N) (u : Mˣ), g n * u = m ^ k

section Ghost

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

/- The map from the stalk of a log structure to the geometric characteristic monoid. -/
private abbrev toGhost (X : LogScheme.{0}) (x : Spec (.of Ω) ⟶ X.scheme) :
    stalk (point x) (logSheaf X) ⟶ ghost X x :=
  stalkMap (point x) (LogStructures.characteristicMap X.scheme.smallEtaleTopology X.log)

private theorem toGhost_surjective (X : LogScheme.{0}) (x : Spec (.of Ω) ⟶ X.scheme) :
    Function.Surjective (toGhost X x) :=
  (stalkMap_quotient (unitPart _ X.log) (IsPushout.of_hasPushout _ _) (point x)).1

private theorem toGhost_eq_iff (X : LogScheme.{0}) (x : Spec (.of Ω) ⟶ X.scheme)
    (m n : stalk (point x) (logSheaf X)) :
    toGhost X x m = toGhost X x n ↔ ∃ u : (stalk (point x) (logSheaf X))ˣ, m = n * u :=
  (stalkMap_quotient (unitPart _ X.log) (IsPushout.of_hasPushout _ _) (point x)).2 m n

variable [InverseImageTheory.{0}] {X Y : LogScheme.{0}} (f : EtaleLogSchemes.Hom X Y)

/- The map of geometric characteristic monoids is induced by the map of stalks. -/
private theorem geometricGhostMap_toGhost (x : Spec (.of Ω) ⟶ X.scheme)
    (m : stalk (point (x ≫ f.map)) (logSheaf Y)) :
    (geometricGhostMap X Y f Ω x).map (toGhost Y (x ≫ f.map) m) = toGhost X x (stalkHom f x m) := by
  obtain ⟨U, a, m, rfl⟩ := exists_germ_eq (point (x ≫ f.map)) m
  rw [stalkHom_germ_lift]
  refine (congrArg _ (stalkMap_germ _ _ a m)).trans ?_
  refine ((geometricGhostMap X Y f Ω x).normalization U a m).trans ?_
  exact (stalkMap_germ _ _ (geometricLift f.map x U a) _).symm

/- A log morphism whose map of stalks is Kummer up to units induces a Kummer map of geometric
characteristic monoids. -/
theorem isKummerMonoidMap_geometricGhostMap (x : Spec (.of Ω) ⟶ X.scheme)
    (h : IsKummerModUnits (stalkHom f x).hom) :
    IsKummerMonoidMap (geometricGhostMap X Y f Ω x).map := by
  constructor
  · intro a b e
    obtain ⟨m, rfl⟩ := toGhost_surjective Y _ a
    obtain ⟨n, rfl⟩ := toGhost_surjective Y _ b
    rw [geometricGhostMap_toGhost, geometricGhostMap_toGhost, toGhost_eq_iff] at e
    obtain ⟨u, hu⟩ := e
    exact (toGhost_eq_iff Y _ m n).mpr (h.inj m n u hu)
  · intro q
    obtain ⟨m, rfl⟩ := toGhost_surjective X x q
    obtain ⟨k, hk, n, u, hu⟩ := h.exists_pow m
    refine ⟨k, hk, toGhost Y _ n, ?_⟩
    rw [geometricGhostMap_toGhost, ← map_pow]
    refine (toGhost_eq_iff X x _ _).mpr ⟨u⁻¹, ?_⟩
    rw [← hu]
    exact (Units.mul_inv_cancel_right _ _).symm

end Ghost

section FieldExtension

variable [InverseImageTheory.{0}] {X Y : LogScheme.{0}} (f : EtaleLogSchemes.Hom X Y)
  {K L : Type} [Field K] [IsSepClosed K] [Field L] [IsSepClosed L] (i : K →+* L)

/- The Kummer property of a map of geometric characteristic monoids may be checked after an
extension of the separably closed field. -/
theorem isKummerMonoidMap_of_fieldExtension (x : Spec (.of K) ⟶ X.scheme)
    (y : Spec (.of L) ⟶ X.scheme) (h : Spec.map (CommRingCat.ofHom i) ≫ x = y)
    (hy : IsKummerMonoidMap (geometricGhostMap X Y f L y).map) :
    IsKummerMonoidMap (geometricGhostMap X Y f K x).map := by
  have h' : Spec.map (CommRingCat.ofHom i) ≫ x ≫ f.map = y ≫ f.map := by
    rw [← Category.assoc, h]
  let cX := fieldExtensionGhostComparison X K L i x y h
  let cY := fieldExtensionGhostComparison Y K L i (x ≫ f.map) (y ≫ f.map) h'
  have hc (m : ghost Y (x ≫ f.map)) : cX.iso.hom ((geometricGhostMap X Y f K x).map m) =
      (geometricGhostMap X Y f L y).map (cY.iso.hom m) := by
    obtain ⟨m, rfl⟩ := toGhost_surjective Y _ m
    obtain ⟨U, a, m, rfl⟩ := exists_germ_eq (point (x ≫ f.map)) m
    have e₁ : (geometricGhostMap X Y f K x).map (toGhost Y _ (germ _ (logSheaf Y) a m)) =
        _ := (congrArg _ (stalkMap_germ _ _ a m)).trans
          ((geometricGhostMap X Y f K x).normalization U a m)
    have e₂ : cY.iso.hom (toGhost Y _ (germ _ (logSheaf Y) a m)) = _ :=
      (congrArg _ (stalkMap_germ _ _ a m)).trans (cY.normalized U a m)
    rw [e₁, e₂]
    refine (cX.normalized _ (geometricLift f.map x U a) _).trans ?_
    refine Eq.trans ?_ ((geometricGhostMap X Y f L y).normalization U _ m).symm
    have e₃ : fieldLift i x y h _ (geometricLift f.map x U a) =
        geometricLift f.map y U (fieldLift i (x ≫ f.map) (y ≫ f.map) h' U a) := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (Spec.map (CommRingCat.ofHom i) ≫ ·)
          (pullback.lift_fst _ _ _)).trans ?_
        exact (pullback.lift_fst _ _ _).symm
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (Spec.map (CommRingCat.ofHom i) ≫ ·)
          (pullback.lift_snd _ _ _)).trans ?_
        exact h.trans (pullback.lift_snd _ _ _).symm
    rw [e₃]
  have bX := ConcreteCategory.bijective_of_isIso cX.iso.hom
  have bY := ConcreteCategory.bijective_of_isIso cY.iso.hom
  refine ⟨fun a b e ↦ bY.1 (hy.1 ?_), fun q ↦ ?_⟩
  · rw [← hc, ← hc, e]
  · obtain ⟨n, hn, p, hp⟩ := hy.2 (cX.iso.hom q)
    obtain ⟨p, rfl⟩ := bY.2 p
    exact ⟨n, hn, p, bX.1 (by rw [hc, hp, map_pow])⟩

end FieldExtension

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
