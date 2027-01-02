/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PathExpansion

/-!
# Tests for ordinary expansions of conjunctive regular path queries
-/

public section

namespace Cslib.Databases.PathExpansionTests

open PathExpansion

private abbrev triangle : Query (RegularExpression Bool) ℕ where
  atoms := [(0, 1, 1), (1, 1, 2), (2, .char true, 0)]
  free := [2, 0, 2]

private def contract : Choice triangle where
  word i := if i.val = 2 then [true] else []
  accepts := by
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

-- Two contractions turn the remaining one-letter path into a loop on one variable.
-- The same identifications act on the free tuple, preserving all three entries.
example :
    ordinaryExpansion contract =
      ⟨[(original contract 0, true, original contract 0)], List.replicate 3 (original contract 0)⟩ ∧
    pathVars contract (2 : Fin 3) = {original contract 0} := by
  have h : original contract 0 = original contract 2 := by
    rw [original, original, Sum.inl.injEq]
    exact Quot.eqvGen_sound (.trans _ 1 _
      (.rel _ _ ⟨(0 : Fin 3), rfl, rfl, rfl⟩) (.rel _ _ ⟨(1 : Fin 3), rfl, rfl, rfl⟩))
  constructor
  · change Query.mk [(original contract 2, true, original contract 0)]
      [original contract 2, original contract 0, original contract 2] = _
    rw [← h]
    rfl
  · rw [pathVars_eq contract (2 : Fin 3) (by decide)]
    ext v
    change (∃ j ≤ 1, vertex contract (2 : Fin 3) j = v) ↔ v = original contract 0
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact h.symm
      · rfl
    · rintro rfl
      exact ⟨1, le_rfl, rfl⟩

-- Equal words at distinct occurrences still have different internal variables.
example {A V : Type*} {Q : Query (RegularExpression A) V} (w : Choice Q)
    (i j : Fin Q.atoms.length) (h : i ≠ j) (hi : 1 < (w.word i).length)
    (hj : 1 < (w.word j).length) : vertex w i 1 ≠ vertex w j 1 := by
  rw [(path_spec w i).2.2.2 1 (by decide) hi, (path_spec w j).2.2.2 1 (by decide) hj]
  simp [h]

end Cslib.Databases.PathExpansionTests
