/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIRotations
public import CSLibExt.Biology.ComputationalBiology.TreeDistanceReduction

/-!
# Realising lists of caterpillars as numbered trees and recovering their clusters
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal

open MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData IsPhyloTree toTree)

-- Forget the vertex numbers of a named tree to recover the drawing used for NNI.
namespace NTree

variable {m : ℕ}

private def shape : NTree → Shape
  | leaf x => .leaf x
  | node _ l r => .node l.shape r.shape

private theorem shape_hang (l : List ℕ) (t : NTree) (x : ℕ) :
    (hang m t x l).shape = spine t.shape (l.map PlaneTree.leaf) := by
  induction l generalizing t x with
  | nil => rfl
  | cons y l ih => rw [hang, ih, shape, shape, List.map_cons, spine_cons]

private theorem shape_block (l : List ℕ) : (block m l).shape = comb l := by
  cases l with
  | nil => rfl
  | cons x l => exact shape_hang l _ _

private theorem shape_join (W : List (List ℕ)) (t : NTree) :
    (join m t W).shape = spine t.shape (W.map comb) := by
  induction W generalizing t with
  | nil => rfl
  | cons l W ih => rw [join, ih, shape, shape_block, List.map_cons, spine_cons]

private theorem mem_sets (t : NTree) {C : Finset (Fin (m + 1))} (h : C ∈ sets m t.shape) :
    ∃ s ∈ t.subs, C = tips m s.shape := by
  induction t with
  | leaf x => exact ⟨_, self_mem_subs _, Finset.mem_singleton.mp h⟩
  | node w l r hl hr =>
    rw [shape, sets_node, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact ⟨_, self_mem_subs _, by rw [shape, tips_node, h]⟩
    · obtain ⟨s, hs, rfl⟩ := hl h
      exact ⟨s, by simp [subs, hs], rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hr h
      exact ⟨s, by simp [subs, hs], rfl⟩

private theorem inner_sub (t : NTree) : ∀ s ∈ t.subs, s.inner ⊆ t.inner := by
  induction t with
  | leaf x => simp [subs]
  | node w l r hl hr =>
    intro s hs
    simp only [subs, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | h | h
    · exact List.Subset.refl _
    · exact fun _ hx => by simp [inner, hl _ h hx]
    · exact fun _ hx => by simp [inner, hr _ h hx]

private theorem nodes_iff (s : NTree) (x : ℕ) :
    x ∈ s.nodes ↔ x ∈ s.shape.leaves ∨ x ∈ s.inner := by
  induction s with
  | leaf y => simp [nodes, shape, PlaneTree.leaves, inner]
  | node w l r hl hr =>
    simp only [nodes, shape, PlaneTree.leaves, inner, List.mem_append, Multiset.mem_add, hl, hr]
    tauto

end NTree

@[expose] public section

namespace Layout

variable {m : ℕ} {W : List (List ℕ)} (h : Layout m W)

include h

-- Attaching leaves along a spine adds their multiset to the initial tree.
omit h in
theorem spine_leaves (t : Shape) (l : List ℕ) :
    (spine t (l.map PlaneTree.leaf)).leaves = t.leaves + (l : Multiset ℕ) := by
  induction l generalizing t with
  | nil => simp [spine]
  | cons x l ih =>
    rw [List.map_cons, spine_cons, ih, PlaneTree.leaves, PlaneTree.leaves, add_assoc]
    simp

private theorem display_leaves : (display W).leaves = (↑(List.range m) : Multiset ℕ) := by
  have aux : ∀ (L : List (List ℕ)) (t : Shape), (∀ l ∈ L, l ≠ []) →
      (spine t (L.map comb)).leaves = t.leaves + (↑L.flatten : Multiset ℕ) := by
    intro L
    induction L with
    | nil => intro t _; simp [spine]
    | cons l L ih =>
      intro t hl
      have hc : (comb l).leaves = (l : Multiset ℕ) := by
        cases l with
        | nil => exact (hl _ List.mem_cons_self rfl).elim
        | cons x xs => rw [comb, spine_leaves, PlaneTree.leaves]; simp
      rw [List.map_cons, spine_cons, ih _ (fun l' h' => hl l' (List.mem_cons_of_mem _ h')),
        PlaneTree.leaves, hc, add_assoc, List.flatten_cons, Multiset.coe_add]
  rw [display, aux W _ h.ne, PlaneTree.leaves, ← Multiset.coe_eq_coe.mpr h.perm]
  simp

-- The drawing uses each taxon except the extra root exactly once.
theorem onTaxa : OnTaxa m (display W) := by
  rw [OnTaxa, draw, PlaneTree.leaves_relabel, h.display_leaves]
  change (↑((List.range m).map (lab m)) : Multiset (Fin (m + 1))) = _
  have hi : Set.InjOn (lab m) (↑(List.range m).toFinset : Set ℕ) := by
    intro x hx y hy he
    have hx' := List.mem_range.mp (List.mem_toFinset.mp hx)
    have hy' := List.mem_range.mp (List.mem_toFinset.mp hy)
    simpa only [lab_val hx', lab_val hy'] using congrArg Fin.val he
  have hn : ((List.range m).map (lab m)).Nodup :=
    List.Nodup.map_on (fun _ hx _ hy => hi (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy))
      List.nodup_range
  have hu : ((List.range m).map (lab m)).toFinset = Finset.univ.erase (Fin.last m) := by
    ext y
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl⟩ he
      have := congrArg Fin.val he
      rw [lab_val hx, Fin.val_last] at this
      omega
    · intro hy
      have hy' : y.val < m := by
        have := y.isLt
        have hne : y.val ≠ m := fun he => hy (Fin.ext he)
        omega
      exact ⟨y.val, hy', Fin.ext (lab_val hy')⟩
  rw [← hu, List.toFinset_val, List.dedup_eq_self.mpr hn]

-- Rooting the encoded tree at label m recovers all the clusters of the drawing.
theorem clusters (hD : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1))) :
    clusterSet (toTree hD) (Fin.last m) = sets m (display W) := by
  have hc := IsBinaryHierarchy.card_add_one h.onTaxa.hierarchy
  have hd := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet (toTree hD) (Fin.last m))
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by omega)
  intro C hC
  have hne : Fin.last m ∉ C := fun hx =>
    (Finset.mem_erase.mp ((h.onTaxa.hierarchy.2.1 C hC).2 hx)).1 rfl
  let t := (NTree.leaf 0).join m W
  have ht : t.shape = display W := NTree.shape_join _ _
  rw [← ht] at hC
  obtain ⟨s, hs, rfl⟩ := NTree.mem_sets t hC
  rw [clusterSet_eq_filter]
  refine Finset.mem_filter.mpr ⟨?_, hne⟩
  refine h.mem_edgeSplits hD hs (p := fun y => y ∈ s.nodes) (fun _ _ => Iff.rfl) ?_
  intro y
  have hlt : ∀ x ∈ s.shape.leaves, x < m := by
    intro x hx
    have aux : ∀ t : NTree, ∀ s ∈ t.subs, s.shape.leaves ≤ t.shape.leaves := by
      intro v
      induction v with
      | leaf x => simp [NTree.subs]
      | node w l r hl hr =>
        intro u hu
        simp only [NTree.subs, List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | h' | h'
        · exact le_rfl
        · exact (hl _ h').trans (Multiset.le_add_right _ _)
        · exact (hr _ h').trans (Multiset.le_add_left _ _)
    have hx' := Multiset.mem_of_le (aux t s hs) hx
    rw [ht, h.display_leaves, Multiset.mem_coe] at hx'
    exact List.mem_range.mp hx'
  have hi : y.val ∉ s.inner := by
    intro hy
    have hm := t.inner_sub _ hs hy
    have hm' := (NTree.join_inner (m := m) W (NTree.leaf 0) h.ne).mem_iff.mp hm
    simp only [NTree.inner, List.nil_append, List.mem_map] at hm'
    obtain ⟨x, hx, he⟩ := hm'
    have hx' := (List.nodup_cons.mp (h.perm.nodup_iff.mpr List.nodup_range)).1
    have := y.isLt
    exact hx' (by rwa [show 0 = x by omega])
  rw [s.nodes_iff, or_iff_left hi, tips, leafSet, Multiset.mem_toFinset, draw,
    PlaneTree.leaves_relabel, Multiset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := hlt _ hx
    rw [lab_val hx']
    exact ⟨hx', hx⟩
  · exact fun hy => ⟨_, hy.2, Fin.ext (lab_val hy.1)⟩

end Layout

end

end MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal
