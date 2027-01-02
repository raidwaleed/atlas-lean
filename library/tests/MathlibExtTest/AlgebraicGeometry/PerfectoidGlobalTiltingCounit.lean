/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import MathlibExt.AlgebraicGeometry.PerfectoidGlobalTiltingCounit

/-!
# Tests for the tilting counit

Consequences of the theorem that the tilting counit is an isomorphism: it is bijective on sections,
restriction of sheaves along relative tilting is fully faithful, and every sheaf on the tilted site
is isomorphic to the tilt of a sheaf on the original site.
-/

namespace PerfectoidGlobalTiltingCounitTest

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

variable (p : ℕ) [Fact p.Prime] (K : AffineUntilting p) (hK : IsField K.pair.ring)
  [(relativeTilting p K).IsContinuous (relativeVTopology p K) ((topology p).over K.tilt.pair)]
  [(untiltSheaves p K).IsRightAdjoint]

include hK

/-- The counit is a bijection from the sections of the tilt of the restriction of a sheaf `F` to
the sections of `F`, over every object over the tilt of `K`. -/
example (F : Sheaf ((topology p).over K.tilt.pair) (Type 1)) (Y : Over K.tilt.pair) :
    Function.Bijective (((tiltingCounit p K).app F).hom.app (op Y) :
      ((tiltSheaves p K).obj ((untiltSheaves p K).obj F)).obj.obj (op Y) → F.obj.obj (op Y)) := by
  have := globalTiltingCounitIsIso p K hK F
  have : IsIso ((tiltingCounit p K).app F).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((tiltingCounit p K).app F)))
  exact (isIso_iff_bijective _).mp inferInstance

/-- Restriction of sheaves along relative tilting is fully faithful. -/
example : (untiltSheaves p K).Full ∧ (untiltSheaves p K).Faithful := by
  have : ∀ F, IsIso ((tiltingAdjunction p K).counit.app F) := globalTiltingCounitIsIso p K hK
  have : IsIso (tiltingAdjunction p K).counit := NatIso.isIso_of_isIso_app _
  have h := (tiltingAdjunction p K).fullyFaithfulROfIsIsoCounit
  exact ⟨h.full, h.faithful⟩

/-- Every sheaf on the tilted site is isomorphic to the tilt of a sheaf on the original site. -/
example : (tiltSheaves p K).EssSurj where
  mem_essImage F :=
    have := globalTiltingCounitIsIso p K hK F
    ⟨(untiltSheaves p K).obj F, ⟨asIso ((tiltingCounit p K).app F)⟩⟩

end PerfectoidGlobalTiltingCounitTest

/--
info: 'WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting.globalTiltingCounitIsIso'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting.globalTiltingCounitIsIso
