/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.NashImplementation
import Mathlib.Tactic

/-!
# Tests for social choice correspondences, mechanisms and Nash implementation

* The preference of the natural numbers ranking larger numbers higher has the lower contour set
  $\{0, 1, 2\}$ at $2$.
* The correspondence choosing every alternative is Maskin monotonic and has no veto power.
* A constant mechanism Nash implements the correspondence choosing its constant.

Each example states its assumptions in its docstring.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.NashImplementation

open MathlibExt.GameTheory.SocialChoice.NashImplementation
open MathlibExt.Economics (Preference)

-- The preference of the natural numbers that ranks larger numbers higher.
private def larger : Preference ℕ where
  R a b := b ≤ a
  complete a b := le_total b a
  trans hab hbc := hbc.trans hab

/-- The preference ranking larger natural numbers higher has the lower contour set
$\{0, 1, 2\}$ at $2$. -/
example : lowerContour 2 larger = {b | b ≤ 2} := rfl

-- The correspondence choosing every alternative, on any domain.
private def everything {N A : Type} [Nonempty A] (D : Set (N → Preference A)) :
    SocialChoiceCorrespondence D where
  F _ := Set.univ
  nonempty _ _ := Set.univ_nonempty

/-- For any agents, any nonempty set of alternatives and any domain, the correspondence choosing
every alternative is Maskin monotonic. -/
example {N A : Type} [Nonempty A] (D : Set (N → Preference A)) : IsMaskinMonotonic (everything D) :=
  fun _ _ _ _ _ _ _ => Set.mem_univ _

/-- For any agents, any nonempty set of alternatives and any domain, the correspondence choosing
every alternative has no veto power. -/
example {N A : Type} [Nonempty A] (D : Set (N → Preference A)) : HasNoVetoPower (everything D) :=
  fun _ _ _ _ _ => Set.mem_univ _

-- The correspondence choosing one alternative, on any domain.
private def constant {N A : Type} (D : Set (N → Preference A)) (a : A) :
    SocialChoiceCorrespondence D where
  F _ := {a}
  nonempty _ _ := Set.singleton_nonempty a

/-- For any agents with decidable equality, any domain and any alternative $a$, the mechanism with
one message for each agent and outcome $a$ Nash implements the correspondence choosing $a$. -/
example {N A : Type} [DecidableEq N] (D : Set (N → Preference A)) (a : A) :
    IsNashImplementable.{0, 0, 0} (constant D a) := by
  refine ⟨⟨fun _ => Unit, fun _ => ⟨()⟩, fun _ => a⟩, fun R _ => ?_⟩
  ext b
  constructor
  · rintro ⟨_, -, rfl⟩
    rfl
  · rintro rfl
    exact ⟨fun _ => (), fun i _ => rel_refl (R i) _, rfl⟩

end MathlibExtTest.GameTheory.SocialChoice.NashImplementation
