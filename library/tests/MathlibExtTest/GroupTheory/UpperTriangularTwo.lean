/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Coset.Card
import MathlibExt.GroupTheory.UpperTriangularTwo

/-! # Tests for the upper triangular subgroup of GL₂ -/

open AutomorphicForm WantedExt.GroupTheory.FlagStabilizersWanted

-- Over the smallest field the diagonal quotient is trivial, leaving just two elements.
example : Nat.card ↥(borelSubgroup (ZMod 2)) = 2 := by
  obtain ⟨_, ⟨e⟩, ⟨f⟩, _⟩ := upperTriangularTwo_unipotent (ZMod 2)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((borelDiagFst (A := ZMod 2)).ker ⊓ (borelDiagSnd (A := ZMod 2)).ker),
    Nat.card_congr f.toEquiv, Nat.card_congr e.toEquiv]
  simp [Nat.card_eq_fintype_card]

-- Neither normality nor solvability requires a finite field.
example : ((borelDiagFst (A := ℚ)).ker ⊓ (borelDiagSnd (A := ℚ)).ker).Normal ∧
    Group.IsSolvable ↥(borelSubgroup ℚ) := by
  obtain ⟨hn, _, _, hs⟩ := upperTriangularTwo_unipotent ℚ
  exact ⟨hn, hs⟩
