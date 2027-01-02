/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Gluing

/-!
# Matching separated cones

A marked leaf list leaves at least one spare leaf at each end and between successive marks.
Two such lists with the same number of marks can be aligned by refining only the gaps.
-/

@[expose] public section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.PrefixTree ThompsonV.Cantor Equiv

/-- A list of marked addresses, in their original order, with a positive gap at every cut. -/
inductive Gapped {α : Type*} : List α → List α → Prop
  | stop (a : α) (l : List α) : Gapped (a::l) []
  | next (a : α) (l : List α) (u : α) {t marks : List α} (ht : Gapped t marks) :
      Gapped ((a::l) ++ u::t) (u::marks)

/-- Applying a function to every address preserves the positions of the marks. -/
theorem Gapped.map {α β : Type*} {l m : List α} (h : Gapped l m) (f : α → β) :
    Gapped (l.map f) (m.map f) := by
  induction h with
  | stop a l => exact .stop _ _
  | next a l u _ ih => simpa using Gapped.next (f a) (l.map f) (f u) ih

private theorem Gapped.prepend {α : Type*} {r s : List α} (h : Gapped r s) (l : List α) :
    Gapped (l ++ r) s := by
  have push {a b : List α} (h' : Gapped a b) (x : α) : Gapped (x::a) b := by
    cases h' with
    | stop y ys => exact .stop _ _
    | next y ys u ht => exact .next x (y::ys) u ht
  induction l with
  | nil => exact h
  | cons x xs ih => exact push ih x

/-- Adjacent blocks concatenate, combining their two touching gaps. -/
theorem Gapped.append {α : Type*} {l m r s : List α} (h : Gapped l m) (k : Gapped r s) :
    Gapped (l ++ r) (m ++ s) := by
  induction h with
  | stop a l => exact k.prepend (a::l)
  | next a l u _ ih => simpa [List.append_assoc] using Gapped.next a l u ih

/-- Mark the specified leaves of both child trees. -/
theorem Gapped.node {a b : PrefixTree} {l r : List (List Bool)} (ha : Gapped a.leaves l)
    (hb : Gapped b.leaves r) : Gapped (node a b).leaves
      ((l.map (false :: ·)) ++ (r.map (true :: ·))) :=
  (ha.map (false :: ·)).append (hb.map (true :: ·))

/-- A tree that installs `T` in the cone of `w`, with just one leaf on each side branch. -/
def frame : List Bool → PrefixTree → PrefixTree
  | [], T => T
  | false :: w, T => node (frame w T) leaf
  | true :: w, T => node leaf (frame w T)

/-- Framing a marked tree prefixes each marked address. -/
theorem Gapped.frame {T : PrefixTree} {l : List (List Bool)} (h : Gapped T.leaves l)
    (w : List Bool) : Gapped (ThompsonSpreadOne.frame w T).leaves (l.map (w ++ ·)) := by
  have hleaf : Gapped leaf.leaves [] := .stop [] []
  induction w with
  | nil => simpa [ThompsonSpreadOne.frame] using h
  | cons b w ih =>
    cases b
    · simpa [ThompsonSpreadOne.frame, List.map_map, Function.comp_def] using ih.node hleaf
    · simpa [ThompsonSpreadOne.frame, List.map_map, Function.comp_def] using hleaf.node ih

private theorem align {a l b r : List (List Bool)} (ha : Gapped a l) (hb : Gapped b r)
    (hlen : l.length = r.length) : ∃ P : List Piece, P.flatMap Piece.dom = a ∧
      P.flatMap Piece.ran = b ∧ ∀ f : Perm Cantor, (∀ u v, Piece.mark u v ∈ P → Rule f u v) →
        List.Forall₂ (Rule f) l r := by
  induction ha generalizing b r with
  | stop x xs =>
    cases hb with
    | stop y ys =>
      exact ⟨[.gap x xs y ys], by simp [Piece.dom], by simp [Piece.ran], fun _ _ => .nil⟩
    | next y ys v ht => simp at hlen
  | next x xs u _ ih =>
    cases hb with
    | stop y ys => simp at hlen
    | next y ys v ht =>
      obtain ⟨P, h₁, h₂, hR⟩ := ih ht (by simpa using hlen)
      refine ⟨.gap x xs y ys :: .mark u v :: P, by simp [Piece.dom, h₁],
        by simp [Piece.ran, h₂], ?_⟩
      intro f hf
      exact .cons (hf u v (by simp)) (hR f (fun i j h => hf i j (by simp [h])))

/-- Simultaneously match all the marked leaf cones from two gapped lists of the same length. -/
theorem match_marks {T U : PrefixTree} {l r : List (List Bool)} (hl : Gapped T.leaves l)
    (hr : Gapped U.leaves r) (hn : l.length = r.length) :
    ∃ f ∈ treeGroup, List.Forall₂ (Rule f) l r := by
  obtain ⟨P, h₁, h₂, hM⟩ := align hl hr hn
  obtain ⟨f, hf, h⟩ := realize_pieces P T U h₁.symm h₂.symm
  exact ⟨f, hf, hM f h⟩

end ThompsonSpreadOne
