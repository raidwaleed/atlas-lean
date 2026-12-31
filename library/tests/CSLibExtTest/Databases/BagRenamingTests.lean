/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.BagRenaming

/-! # Tests of renaming, repeated atoms and nullary relations -/

namespace Cslib.Databases.BagRenamingTests

open ConjunctiveQueries ConjunctiveQueries.BagRenaming
open ConjunctiveQueries.BagContainment (bodyVars)

private def schema : WithConstants.Schema := ⟨{0, 1}, id⟩

private def source : Query schema 2 :=
  ⟨⟨[3, 3], [(0, []), (1, [3])]⟩, by decide, by decide, rfl⟩

private def target : Query schema 2 :=
  ⟨⟨[8, 8], [(1, [8]), (0, [])]⟩, by decide, by decide, rfl⟩

-- Rename the single variable at both head positions and reverse the body order.
example : Isomorphic source target := by
  let e : ↥(bodyVars source.cq) ≃ ↥(bodyVars target.cq) :=
    { toFun := fun _ => ⟨8, by decide⟩
      invFun := fun _ => ⟨3, by decide⟩
      left_inv := by rintro ⟨x, hx⟩; simp [source, bodyVars] at hx; subst x; rfl
      right_inv := by rintro ⟨x, hx⟩; simp [target, bodyVars] at hx; subst x; rfl }
  exact ⟨e, rfl, Multiset.coe_eq_coe.mpr (List.Perm.swap (1, [8]) (0, []) [])⟩

private def repeated : Query schema 2 :=
  ⟨⟨[8, 8], [(1, [8]), (1, [8]), (0, [])]⟩, by decide, by decide, rfl⟩

-- Having the same set of atoms does not suffice.
example : ¬ Isomorphic target repeated := by
  rintro ⟨e, _, hb⟩
  have h := congrArg Multiset.card hb
  rw [Multiset.card_map, Multiset.coe_card, Multiset.coe_card] at h
  exact (by decide : 2 ≠ 3) h

-- An empty body and a nullary atom have the same empty variable support.
example :
    let q : Query schema 0 := ⟨⟨[], []⟩, by decide, by decide, rfl⟩
    let q' : Query schema 0 := ⟨⟨[], [(0, [])]⟩, by decide, by decide, rfl⟩
    ¬ Isomorphic q q' := by
  intro q q'
  rw [((isomorphism_iff_counts q q').2 (by decide) (by decide)).2]
  intro h
  exact (by decide : 0 ≠ 1) (congrArg Multiset.card h)

end Cslib.Databases.BagRenamingTests
