/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreePairs
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Codes

/-!
# Restricting an ordered tree pair to a cone

If a tree-pair action preserves the two halves, filtering both leaf lists by the first bit
and deleting that bit gives a diagram for the restriction. Iteration identifies maps supported
in a cone with local copies of the ordered tree-pair group.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor ThompsonV.PrefixTree Equiv

private def strip (d : Bool) : List Bool → Option (List Bool)
  | [] => none
  | b::t => if b = d then some t else none

private theorem strip_map (d b : Bool) (l : List (List Bool)) :
    (l.map (b :: ·)).filterMap (strip d) = if b = d then l else [] := by
  by_cases h : b = d <;> simp [List.filterMap_map, Function.comp_def, strip, h]

private def part (d : Bool) (L R : PrefixTree) := if d then R else L

private theorem strip_tree (d : Bool) (L R : PrefixTree) :
    (node L R).leaves.filterMap (strip d) = (part d L R).leaves := by
  rw [leaves_node, List.filterMap_append, strip_map, strip_map]
  cases d <;> simp [part]

private theorem filter_rules {f : Perm Cantor} (hp : ∀ p, f p 0 = p 0) (d : Bool)
    {l m : List (List Bool)} (h : List.Forall₂ (Rule f) l m) (hl : [] ∉ l) (hm : [] ∉ m) :
    List.Forall₂ (Rule (fun q => tail (f (cons d q))))
      (l.filterMap (strip d)) (m.filterMap (strip d)) := by
  induction h with
  | nil => exact .nil
  | @cons u v us vs huv _ ih =>
    obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil (fun e => hl (e ▸ List.mem_cons_self))
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil (fun e => hm (e ▸ List.mem_cons_self))
    have hbit := (hp (pre (b::u) (fun _ => false))).symm.trans
      (congrFun (huv fun _ => false) 0)
    change b = c at hbit; subst c
    have ht := ih (fun he => hl (List.mem_cons_of_mem _ he))
      (fun he => hm (List.mem_cons_of_mem _ he))
    by_cases he : b = d
    · subst b; simp only [List.filterMap_cons, strip, ↓reduceIte]
      exact .cons (fun q => congrArg tail (huv q)) ht
    · simpa [strip, he] using ht

private theorem node_diagram {f : Perm Cantor} (hf : f ∈ treeGroup) :
    ∃ A B C D, TreeRule f (node A B) (node C D) := by
  obtain ⟨T, U, h⟩ := hf
  have ht := T.size_pos
  have hu := U.size_pos
  have hs := h.split ht
  cases hT : T.split 0 with
  | leaf => exact (split_ne_leaf ht hT).elim
  | node A B =>
    cases hU : U.split 0 with
    | leaf => exact (split_ne_leaf hu hU).elim
    | node C D => exact ⟨A, B, C, D, by simpa only [hT, hU] using hs⟩

/-- On either invariant half, the tail action of an ordered tree pair is an ordered tree pair. -/
theorem section_of_preserves_bit {f : Perm Cantor} (hf : f ∈ treeGroup)
    (hp : ∀ p, f p 0 = p 0) (d : Bool) : ∃ g ∈ treeGroup, ∀ q, f (cons d q) = cons d (g q) := by
  obtain ⟨A, B, C, D, h⟩ := node_diagram hf
  have hr := filter_rules hp d h (by simp [leaves_node]) (by simp [leaves_node])
  rw [strip_tree, strip_tree] at hr
  obtain ⟨g, hg, hgr⟩ := realize_tree_pair (part d A B) (part d C D) (by simpa using hr.length_eq)
  refine ⟨g, treeGroup_eq_closure ▸ hg, fun q => ?_⟩
  obtain ⟨i, z, rfl⟩ := (part d A B).cover q
  have hi : i.val < (part d C D).leaves.length := by simp [← hgr.size_eq]
  have e := ((List.forall₂_iff_get.mp hr).2 i.val (by simp) hi z).trans
    (((List.forall₂_iff_get.mp hgr).2 i.val (by simp) hi z).symm)
  rw [← cons_tail (f (cons d _)), hp, cons_zero]
  exact congrArg (cons d) e

private theorem extract_bit {f : Perm Cantor} (hf : f ∈ treeGroup) (d : Bool)
    (hfix : ∀ p : Cantor, p 0 ≠ d → f p = p) : ∃ g ∈ treeGroup, f = iota [d] g := by
  have hp (p : Cantor) : f p 0 = p 0 := by
    by_cases he : p 0 = d
    · by_contra hn
      have hff := hfix (f p) (he ▸ hn)
      exact hn (congrFun (f.injective hff) 0)
    · rw [hfix p he]
  obtain ⟨g, hg, h⟩ := section_of_preserves_bit hf hp d
  refine ⟨g, hg, Equiv.ext fun p => ?_⟩
  by_cases he : p 0 = d
  · have e : p = pre [d] (tail p) := by rw [← he]; exact (cons_tail _).symm
    conv_lhs => rw [e]
    conv_rhs => rw [e, iota_pre]
    exact h _
  · rw [iota_of_ne (by simpa [take] using he), hfix p he]

/-- A tree-pair permutation supported on the cone of `w` is an actual copy there of a
permutation in the same group, not merely an action with a matching germ. -/
theorem extract_on_cone {f : Perm Cantor} (hf : f ∈ treeGroup) {w : List Bool}
    (hfix : ∀ p ∉ Set.range (pre w), f p = p) : ∃ g ∈ treeGroup, f = iota w g := by
  induction w generalizing f with
  | nil => exact ⟨f, hf, (iota_nil f).symm⟩
  | cons d w ih =>
    obtain ⟨g, hg, he⟩ := extract_bit hf d (fun p hp => hfix p (by
      rintro ⟨q, rfl⟩; exact hp rfl))
    have hgfix (p : Cantor) (hp : p ∉ Set.range (pre w)) : g p = p := by
      have hn : pre [d] p ∉ Set.range (pre (d::w)) := by
        rintro ⟨q, hq⟩
        exact hp ⟨q, congrArg tail hq⟩
      have h := hfix _ hn
      rw [he, iota_pre] at h
      exact pre_inj.mp h
    obtain ⟨g', hg', he'⟩ := ih hg hgfix
    refine ⟨g', hg', ?_⟩
    rw [he, he', ← iota_append]; rfl

private theorem left_copy {f : Perm Cantor} {A B : PrefixTree} (h : TreeRule f A B) :
    TreeRule (iota [false] f) (node A leaf) (node B leaf) := by
  unfold TreeRule at *
  simp only [leaves_node, leaves_leaf, List.map_cons, List.map_nil]
  apply List.rel_append
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun _ _ hr => hr.iota [false]
  · exact .cons (fun q => iota_of_ne (by simp [take]) f) .nil

/-- Placing an ordered tree-pair permutation inside one cone preserves the ordered-tree model. -/
theorem localize_mem {f : Perm Cantor} (hf : f ∈ treeGroup) (w : List Bool) :
    iota w f ∈ treeGroup := by
  induction w with
  | nil => simpa [iota_nil] using hf
  | cons b w ih =>
    obtain ⟨A, B, h⟩ := ih
    rw [show b::w = [b] ++ w by rfl, iota_append]
    cases b
    · exact ⟨_, _, left_copy h⟩
    · exact ⟨_, _, h.node_leaf⟩

end ThompsonSpreadOne
