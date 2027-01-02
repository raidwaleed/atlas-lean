/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MaskinNashImplementation

/-!
# Tests for Maskin's Nash implementation theorem

* With three agents and two alternatives, the correspondence choosing every alternative on any
  domain is Nash implementable.
* Every Nash implementable correspondence is Maskin monotonic.

Each example states its assumptions in its docstring.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.MaskinNashImplementation

open MathlibExt.GameTheory.SocialChoice.NashImplementation
open MathlibExt.Economics (Preference)

-- The correspondence choosing every alternative, on any domain.
private def everything {N A : Type} [Nonempty A] (D : Set (N → Preference A)) :
    SocialChoiceCorrespondence D where
  F _ := Set.univ
  nonempty _ _ := Set.univ_nonempty

/-- For three agents, two alternatives and any domain, the correspondence choosing every
alternative is Nash implementable. -/
example (D : Set (Fin 3 → Preference Bool)) : IsNashImplementable.{0, 0, 0} (everything D) :=
  isNashImplementable_of_isMaskinMonotonic_of_hasNoVetoPower (by simp)
    (fun _ _ _ _ _ _ _ => Set.mem_univ _) fun _ _ _ _ _ => Set.mem_univ _

/-- For any agents with decidable equality, any alternatives and any domain, a correspondence that
is Nash implementable with messages in the first universe is Maskin monotonic. -/
example {N A : Type} [DecidableEq N] {D : Set (N → Preference A)} {F : SocialChoiceCorrespondence D}
    (h : IsNashImplementable.{0, 0, 0} F) : IsMaskinMonotonic F :=
  isMaskinMonotonic_of_isNashImplementable h

end MathlibExtTest.GameTheory.SocialChoice.MaskinNashImplementation
