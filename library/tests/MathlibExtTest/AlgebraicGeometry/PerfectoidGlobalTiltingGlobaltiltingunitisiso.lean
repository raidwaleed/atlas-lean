/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import MathlibExt.AlgebraicGeometry.PerfectoidGlobalTiltingGlobaltiltingunitisiso

/-!
# Tests for the tilting unit

Consequences of the theorem that the tilting unit is an isomorphism: it is bijective on sections,
the global tilting functor on sheaves is fully faithful, and every sheaf on the original site is
the restriction of a sheaf on the tilted site.
-/

namespace PerfectoidGlobalTiltingUnitTest

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

variable (p : ℕ) [Fact p.Prime] (K : AffineUntilting p) (hK : IsField K.pair.ring)
  [(relativeTilting p K).IsContinuous (relativeVTopology p K) ((topology p).over K.tilt.pair)]
  [(untiltSheaves p K).IsRightAdjoint]

include hK

/-- The value of a sheaf `F` at an untilt `T` over `K` is the value of the tilt of `F` at the tilt
of `T`, through the unit. -/
example (F : Sheaf (relativeVTopology p K) (Type 1)) (T : RelativeAffine p K) :
    Function.Bijective (((tiltingUnit p K).app F).hom.app (op T) :
      F.obj.obj (op T) → ((tiltSheaves p K).obj F).obj.obj (op ((relativeTilting p K).obj T))) := by
  have := globalTiltingUnitIsIso p K hK F
  have : IsIso ((tiltingUnit p K).app F).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((tiltingUnit p K).app F)))
  exact (isIso_iff_bijective _).mp inferInstance

/-- Tilting of sheaves is fully faithful. -/
example : (tiltSheaves p K).Full ∧ (tiltSheaves p K).Faithful := by
  have : ∀ F, IsIso ((tiltingAdjunction p K).unit.app F) := globalTiltingUnitIsIso p K hK
  have : IsIso (tiltingAdjunction p K).unit := NatIso.isIso_of_isIso_app _
  have h := (tiltingAdjunction p K).fullyFaithfulLOfIsIsoUnit
  exact ⟨h.full, h.faithful⟩

/-- Every sheaf on the original site is the restriction of a sheaf on the tilted site. -/
example : (untiltSheaves p K).EssSurj where
  mem_essImage F :=
    have := globalTiltingUnitIsIso p K hK F
    ⟨(tiltSheaves p K).obj F, ⟨(asIso ((tiltingUnit p K).app F)).symm⟩⟩

end PerfectoidGlobalTiltingUnitTest

/--
info: 'WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting.globalTiltingUnitIsIso'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting.globalTiltingUnitIsIso
