/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.Berge.LinkedTwoJoin

/-! # The short path condition for two-joins -/

namespace MathlibExtTest.BergeTwoJoin

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

private abbrev Vertex := Bool × Fin 3

private def endAt (i : Bool) : Fin 3 := if i then 0 else 2

private def side (b : Bool) : Wing Vertex where
  zone := {v | v.1 = b}
  port i := {(b, endAt i)}
  sub := by rintro i _ rfl; rfl
  live := fun i => ⟨(b, endAt i), rfl⟩
  unique := by
    intro x i j hi hj
    have eq : endAt i = endAt j := congrArg Prod.snd
      ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))
    cases i <;> cases j <;> simp [endAt] at eq ⊢
  large := by
    have three : ∀ (r : Bool) (x y : Vertex), ∃ i : Fin 3, (r, i) ≠ x ∧ (r, i) ≠ y := by decide
    intro x y
    obtain ⟨i, a, c⟩ := three b x y
    exact ⟨(b, i), rfl, a, c⟩

-- A six-cycle. The switch adds the two chords closing each three-vertex side into a triangle.
private def graph (chords : Bool) : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧
    ((x.1 = y.1 ∧ (chords = true ∨ x.2 = 1 ∨ y.2 = 1)) ∨ x.2 = y.2 ∧ x.2 ≠ 1)
  symm := by cases chords <;> exact ⟨by decide +kernel⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem seam (chords : Bool) : Seam (graph chords) (side true) (side false) where
  partition x := by change x.1 = true ↔ x.1 ≠ false; cases x.1 <;> decide
  cross := by
    rintro ⟨b, i⟩ ⟨c, j⟩ (hb : b = true) (hc : c = false)
    subst b c
    change (graph chords).Adj (true, i) (false, j) ↔
      ∃ s, (true, i) = (true, endAt s) ∧ (false, j) = (false, endAt s)
    simp [graph, endAt, Bool.exists_bool]
    fin_cases i <;> fin_cases j <;> decide

private theorem linked (chords b : Bool) : (side b).Linked (graph chords) := by
  let H := (graph chords).induce (side b).zone
  let mid : (side b).zone := ⟨(b, 1), rfl⟩
  have reach (x : (side b).zone) : H.Reachable x mid := by
    by_cases eq : x = mid
    · exact eq ▸ SimpleGraph.Reachable.refl x
    have adj : H.Adj x mid := ⟨fun e => eq (Subtype.ext e), .inl ⟨x.property, .inr (.inr rfl)⟩⟩
    exact adj.reachable
  intro K i
  induction K using ConnectedComponent.ind with
  | _ x =>
    let u : (side b).zone := ⟨(b, endAt i), rfl⟩
    exact ⟨u, ConnectedComponent.sound ((reach u).trans (reach x).symm), rfl⟩

private theorem short (b : Bool) : (side b).Short (graph false) := by
  refine ⟨(b, 0), (b, 1), (b, 2), ?_, rfl, rfl, ?_, ?_, ?_⟩
  · ext ⟨c, i⟩
    simp [side]
    fin_cases i <;> simp
  all_goals simp [graph]

-- The component and crossing conditions alone would accept this cut.
example : Seam (graph false) (side true) (side false) ∧
    (side true).Linked (graph false) ∧ (side false).Linked (graph false) ∧
    (side true).Short (graph false) ∧ (side false).Short (graph false) :=
  ⟨seam false, linked false true, linked false false, short true, short false⟩

-- The two chords turn the same cut into a linked two-join.
private theorem not_short (b : Bool) : ¬(side b).Short (graph true) := by
  have h : (graph true).Adj (b, 0) (b, 2) := by simp [graph]
  exact Wing.not_short_of_adj (x := (b, 0)) (y := (b, 2)) rfl rfl h

example : HasTwoJoin (graph true) :=
  ⟨side true, side false, seam true, ⟨linked true true, linked true false⟩,
    not_short true, not_short false⟩

end MathlibExtTest.BergeTwoJoin
