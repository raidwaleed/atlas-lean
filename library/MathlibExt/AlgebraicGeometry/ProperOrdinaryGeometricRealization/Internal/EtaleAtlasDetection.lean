/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasOpen
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OpenFiltration

/-!
# Detection by the successive opens of an affine étale atlas

Filter the coefficient family by the changed ordered charts. The tests at each step are
inverse images of bounded above complexes which are perfect on that open of the original
family. The criterion separates lifting these tests from detection on successive differences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

universe u
attribute [local instance] HasDerivedCategory.standard

variable {D : ProperSpaceSituation.{u}} {B B' : FamilyTest D} (g : B' ⟶ B)
    (U : EtaleChart (familySpace D B)) [IsAffine U.scheme] [IsAffine (pair U U).scheme]

/- The open condition given by the base change of the chart of level `n`. -/
abbrev changeLevel (n : ℕ) := domain (chart g (orderedChart U n))

private theorem nested_levels (n : ℕ) (W : EtaleChart (familySpace D B')) :
    (changeLevel g U (n + 1)).holds W → (changeLevel g U n).holds W :=
  domain_mono (map g (forgetLeg U n)) W

private theorem singleton_epi (h : Epi U.map) : Epi (orderedChart U 0).map := by
  have e := (singleton U).commutes
  have he : Epi (represented.map (singleton U).schemeMap ≫ (orderedChart U 0).map) := by
    rw [e]
    exact h
  exact epi_of_epi (represented.map (singleton U).schemeMap) (orderedChart U 0).map

private theorem changed_empty {V : EtaleChart (familySpace D B)} [IsEmpty V.scheme] :
    IsEmpty (chart g V).scheme := ⟨fun z => isEmptyElim (projection g V z)⟩

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (Q : PullbackSystem.{u})

/- `E` is bounded above and perfect on the affine charts contained in level `n`. -/
def LevelPerfect (n : ℕ) (E : Derived (familySpace D B)) : Prop :=
  (∃ a : ℤ, E.IsLE a) ∧ ∀ V : AffineSourceChart (familySpace D B), level U n V.chart = ⊤ →
    IsAffinePerfect (J V.ring) ((affineChartRestriction O L C V).obj E)

/- The pullbacks of the objects perfect at level `n`. -/
def inputs (n : ℕ) : ObjectProperty (Derived (familySpace D B')) := fun Y =>
  ∃ E, LevelPerfect U L J C n E ∧ Nonempty (Y ≅ (pull Q (familyMap g)).obj E)

/- Objects perfect at level `n + 1` extend to level `n`, up to retracts. -/
def ExtensionStep (n : ℕ) : Prop := ∀ E, LevelPerfect U L J C (n + 1) E →
  ∃ E', LevelPerfect U L J C n E' ∧ Nonempty (Retract
    ((restrictOpen (chart g (orderedChart U (n + 1)))).obj ((pull Q (familyMap g)).obj E))
    ((restrictOpen (chart g (orderedChart U (n + 1)))).obj ((pull Q (familyMap g)).obj E')))

private theorem lift_inputs (n : ℕ) (h : ExtensionStep g U L J C Q n) :
    LiftTests (structureRing _) (changeLevel g U) (inputs g U L J C Q) n := by
  rintro Y ⟨E, he, ⟨i⟩⟩
  obtain ⟨E', he', ⟨r⟩⟩ := h E he
  exact ⟨_, ⟨E', he', ⟨Iso.refl _⟩⟩,
    ⟨(Retract.ofIso ((derived (changeLevel g U (n + 1)) _).mapIso i)).trans r⟩⟩

variable (N : Derived (familySpace D B'))

/- The statement `Detect` for the levels and the pullbacks of perfect objects. -/
abbrev LevelDetect := Detect (structureRing _) (changeLevel g U) N (inputs g U L J C Q)

/- The statement `Difference` for the levels of the base-changed charts. -/
abbrev OffNext := Difference (structureRing _) (changeLevel g U) N

private theorem first_level (hu : Epi U.map) (h : ∀ E : Derived (familySpace D B),
    IsSourcePerfect O L J C E →
    Vanishes N ((pull Q (familyMap g)).obj E)) : LevelDetect g U L J C Q N 0 := by
  rintro Y ⟨E, ⟨-, hE⟩, ⟨i⟩⟩
  have hj := full_open C _ Y (chart_epi g (singleton_epi U hu))
  exact (h E fun V => hE V (level_zero U hu _)).retract
    (Retract.ofIso (asIso ((openMap (chart g (orderedChart U 0))).app Y) ≪≫ i))

/- An `N` without maps from pulled-back perfect objects is zero, given the level steps. -/
theorem detection [IsAffine B.scheme] (hu : Epi U.map)
    (h₀ : ∀ E : Derived (familySpace D B), IsSourcePerfect O L J C E →
      Vanishes N ((pull Q (familyMap g)).obj E))
    (hl : ∀ n, ExtensionStep g U L J C Q n)
    (hd : ∀ n, LevelDetect g U L J C Q N n → OffNext g U N n) : IsZero N := by
  obtain ⟨b, hb⟩ := width U
  have := tuple_affine U b
  have := ordered_empty U b hb (Nat.lt_succ_self b)
  have := changed_empty g (V := orderedChart U b)
  exact filtered (structureRing _) (changeLevel g U) N (inputs g U L J C Q)
    (nested_levels g U) (fun n => lift_inputs g U L J C Q n (hl n)) hd
    (first_level g U L J C Q N hu h₀) b (full_open C _ N (chart_epi g (singleton_epi U hu)))
    (empty_open C (chart g (orderedChart U b)) N)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
