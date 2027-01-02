/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupTriangularSystems

/-! # Tests for triangular presentations over a nonabelian free group -/

open MathlibExt.GroupTheory.PrenexSentenceShared

-- A single marked system distinguishes the two truth values of the literal `x₀ ≠ 1`.
example : ∃ (S : List Word) (j : ℕ), (∀ w ∈ S, w.length ≤ 3) ∧
    ∀ v : ℕ → FreeGroup Bool,
      let solves := fun a : ℕ → FreeGroup Bool => ∀ w ∈ S,
        evalWord (fun i => if i.unpair.1 = 0 then v i.unpair.2 else a i.unpair.2) w = 1
      (∃ a, solves a ∧ a j = 1) ∧ (v 0 ≠ 1 ↔ ∃ a, solves a ∧ a j ≠ 1) := by
  obtain ⟨τ, -, ht⟩ := CNF.exists_triangular_system
  let q : CNF := [[(false, [(0, true)])]]
  refine ⟨(τ q).1, (τ q).2, (ht q).1, fun v => ?_⟩
  have he : q.HoldsAt v ↔ v 0 ≠ 1 := by simp [q, CNF.HoldsAt, evalWord]
  exact ⟨((ht q).2 Bool v).1, he.symm.trans ((ht q).2 Bool v).2⟩

-- With an empty clause the equations are still soluble, but the output is forced to be one.
example (v : ℕ → FreeGroup ℕ) : ∃ (S : List Word) (j : ℕ),
    let solves := fun a : ℕ → FreeGroup ℕ => ∀ w ∈ S,
      evalWord (fun i => if i.unpair.1 = 0 then v i.unpair.2 else a i.unpair.2) w = 1
    (∃ a, solves a) ∧ ∀ a, solves a → a j = 1 := by
  obtain ⟨τ, -, ht⟩ := CNF.exists_triangular_system
  obtain ⟨⟨a, ha, -⟩, hd⟩ := (ht [[]]).2 ℕ v
  refine ⟨(τ [[]]).1, (τ [[]]).2, ⟨a, ha⟩, fun b hb => ?_⟩
  by_contra h
  have := hd.mpr ⟨b, hb, h⟩
  simp [CNF.HoldsAt] at this
