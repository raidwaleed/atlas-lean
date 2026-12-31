/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIDistanceSplits
public import MathlibExt.Combinatorics.Enumerative.CollessIndex

/-!
# Reassociating a planar drawing gives an NNI path
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData IsPhyloTree toTree)

-- The hierarchy lemmas here are local versions of the private lemmas in UnrootedBinaryTreeCount.
universe u

/- The leaf set of a planar tree, as a finset. -/
def leafSet {α : Type u} [DecidableEq α] (t : PlaneTree α) : Finset α :=
  t.leaves.toFinset

/- The clusters of a planar tree (the leaf sets of its subtrees), as a finset. -/
def clusterFinset {α : Type u} [DecidableEq α] : PlaneTree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node l r => insert (leafSet l ∪ leafSet r) (clusterFinset l ∪ clusterFinset r)

private theorem leafSet_node {α : Type u} [DecidableEq α] (l r : PlaneTree α) :
    leafSet (.node l r) = leafSet l ∪ leafSet r := by
  simp [leafSet, PlaneTree.leaves, Multiset.toFinset_add]

private theorem leafSet_mem {α : Type u} [DecidableEq α] (t : PlaneTree α) :
    leafSet t ∈ clusterFinset t := by
  cases t with
  | leaf a => simp [clusterFinset, leafSet, PlaneTree.leaves]
  | node l r => simp [clusterFinset, leafSet_node]

private theorem nodup_disjoint {α : Type u} [DecidableEq α] {l r : PlaneTree α}
    (h : (PlaneTree.node l r).leaves.Nodup) :
    l.leaves.Nodup ∧ r.leaves.Nodup ∧ Disjoint (leafSet l) (leafSet r) := by
  obtain ⟨h1, h2, h3⟩ := Multiset.nodup_add.mp h
  refine ⟨h1, h2, Finset.disjoint_left.mpr fun x hx hx' => ?_⟩
  exact Multiset.disjoint_left.mp h3 (Multiset.mem_toFinset.mp hx)
    (Multiset.mem_toFinset.mp hx')

private theorem isBinaryHierarchy_clusterFinset {α : Type u} [DecidableEq α]
    (t : PlaneTree α) (hn : t.leaves.Nodup) :
    IsBinaryHierarchy (leafSet t) (clusterFinset t) := by
  induction t with
  | leaf a => simpa [leafSet, PlaneTree.leaves, clusterFinset] using isBinaryHierarchy_singleton a
  | node l r hl hr =>
    obtain ⟨hnl, hnr, hd⟩ := nodup_disjoint hn
    rw [clusterFinset, leafSet_node]
    exact isBinaryHierarchy_combine (hl hnl) (hr hnr) hd rfl

open PlaneTree

-- A planar drawing before the natural-number labels are cast to the taxon type.
abbrev Shape := PlaneTree ℕ

-- Read a number modulo m + 1 as a taxon.
def lab (m x : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) x

-- A label below the root index survives the cast unchanged.
theorem lab_val {m x : ℕ} (h : x < m) : (lab m x).val = x := Nat.mod_eq_of_lt (by omega)

-- Relabel the leaves without changing the drawing.
def draw (m : ℕ) : Shape → PlaneTree (Fin (m + 1)) := relabel (lab m)

-- The leaf set after relabelling.
def tips (m : ℕ) (t : Shape) := leafSet (draw m t)

-- All subtree leaf sets after relabelling.
def sets (m : ℕ) (t : Shape) := clusterFinset (draw m t)

-- Joining two drawings takes the union of their leaf sets.
theorem tips_node (m : ℕ) (s t : Shape) : tips m (node s t) = tips m s ∪ tips m t :=
  leafSet_node _ _

-- A join adds the combined leaf set to the two families of clusters.
theorem sets_node (m : ℕ) (s t : Shape) :
    sets m (node s t) = insert (tips m s ∪ tips m t) (sets m s ∪ sets m t) := rfl

-- The whole leaf set is a cluster.
theorem tips_mem (m : ℕ) (t : Shape) : tips m t ∈ sets m t := leafSet_mem _

-- Each taxon other than the extra root occurs exactly once and the root is absent.
def OnTaxa (m : ℕ) (t : Shape) : Prop :=
  (draw m t).leaves = (Finset.univ.erase (Fin.last m)).val

-- A drawing on these taxa determines a binary hierarchy away from the root.
theorem OnTaxa.hierarchy {m : ℕ} {t : Shape} (h : OnTaxa m t) :
    IsBinaryHierarchy (Finset.univ.erase (Fin.last m)) (sets m t) := by
  unfold OnTaxa at h
  have hn : (draw m t).leaves.Nodup := by rw [h]; exact Finset.nodup _
  have hh := isBinaryHierarchy_clusterFinset (draw m t) hn
  have hs : leafSet (draw m t) = Finset.univ.erase (Fin.last m) := by
    ext x
    rw [leafSet, Multiset.mem_toFinset, h, Finset.mem_val]
  rwa [hs] at hh

-- Join a list of branches along a spine starting at t.
def spine (t : Shape) (l : List Shape) : Shape := l.foldl node t

-- Attach the first branch before continuing along the spine.
theorem spine_cons (t y : Shape) (l : List Shape) : spine t (y :: l) = spine (node t y) l := rfl

-- Attaching two successive lists agrees with attaching their concatenation.
theorem spine_append (t : Shape) (l r : List Shape) :
    spine t (l ++ r) = spine (spine t l) r := List.foldl_append

-- Fold a nonempty list of labels into a caterpillar; use leaf zero for an empty list.
def comb : List ℕ → Shape
  | [] => leaf 0
  | y :: ys => spine (leaf y) (ys.map leaf)

-- Attach the caterpillars of the blocks in order to a spine starting at leaf zero.
def display (W : List (List ℕ)) := spine (leaf 0) (W.map comb)

-- A nonempty prefix of a caterpillar can serve as the initial tree.
theorem comb_append {l : List ℕ} (hl : l ≠ []) (r : List ℕ) :
    comb (l ++ r) = spine (comb l) (r.map leaf) := by
  cases l with
  | nil => contradiction
  | cons x l => simp only [List.cons_append, comb, List.map_append, spine_append]

/- `Rot s t k` certifies a path of cost at most k between drawings with the same leaf
multiset. Preserving every relabelled cluster family is free; replacing one entry costs
at most one. The rules apply inside joins before we check the labels with `OnTaxa`. -/
inductive Rot : Shape → Shape → ℕ → Prop where
  | same {s t : Shape} (hl : s.leaves = t.leaves) (h : ∀ m, sets m s = sets m t) : Rot s t 0
  | step {s t : Shape} (hl : s.leaves = t.leaves)
      (h : ∀ m, ∃ A B Z, sets m s = insert A Z ∧ sets m t = insert B Z) : Rot s t 1
  | trans {s t u : Shape} {k j : ℕ} : Rot s t k → Rot t u j → Rot s u (k + j)
  | mono {s t : Shape} {k j : ℕ} : Rot s t k → k ≤ j → Rot s t j

namespace Rot

variable {s t u : Shape} {k j : ℕ}

-- No change costs zero.
theorem refl (s : Shape) : Rot s s 0 := .same rfl fun _ => rfl

-- A path can be reversed at the same cost.
theorem symm (h : Rot s t k) : Rot t s k := by
  induction h with
  | same hl h => exact .same hl.symm fun m => (h m).symm
  | step hl h =>
    refine .step hl.symm fun m => ?_
    obtain ⟨A, B, Z, hA, hB⟩ := h m
    exact ⟨B, A, Z, hB, hA⟩
  | trans _ _ h1 h2 => rw [Nat.add_comm]; exact h2.trans h1
  | mono _ h ih => exact ih.mono h

private theorem tips_eq (m : ℕ) (h : s.leaves = t.leaves) : tips m s = tips m t := by
  simp only [tips, leafSet, draw, leaves_relabel, h]

-- Carry a path out inside the left branch of a join.
theorem left (h : Rot s t k) (u : Shape) : Rot (node s u) (node t u) k := by
  induction h with
  | same hl h =>
    refine .same (congrArg (· + u.leaves) hl) fun m => ?_
    rw [sets_node, sets_node, h m, tips_eq m hl]
  | step hl h =>
    refine .step (congrArg (· + u.leaves) hl) fun m => ?_
    obtain ⟨A, B, Z, hA, hB⟩ := h m
    rw [sets_node, sets_node, tips_eq m hl, hA, hB]
    exact ⟨A, B, _, by rw [Finset.insert_union, Finset.insert_comm],
      by rw [Finset.insert_union, Finset.insert_comm]⟩
  | trans _ _ h1 h2 => exact h1.trans h2
  | mono _ h ih => exact ih.mono h

-- Exchanging the two children preserves all clusters.
theorem swap (s t : Shape) : Rot (node s t) (node t s) 0 := by
  refine .same (add_comm _ _) fun m => ?_
  rw [sets_node, sets_node, Finset.union_comm (tips m s), Finset.union_comm (sets m s)]

-- Carry a path out inside the right branch of a join.
theorem right (h : Rot s t k) (u : Shape) : Rot (node u s) (node u t) k := by
  simpa using ((swap u s).trans (h.left u)).trans (swap t u)

-- One reassociation costs at most one exchange.
theorem assoc (s t u : Shape) : Rot (node (node s t) u) (node s (node t u)) 1 := by
  refine .step (add_assoc _ _ _) fun m => ?_
  refine ⟨tips m s ∪ tips m t, tips m t ∪ tips m u,
    insert (tips m s ∪ (tips m t ∪ tips m u)) (sets m s ∪ (sets m t ∪ sets m u)), ?_, ?_⟩
  · simp only [sets_node, tips_node, Finset.insert_union, Finset.union_assoc]
    rw [Finset.insert_comm]
  · simp only [sets_node, tips_node, Finset.union_insert]
    rw [Finset.insert_comm]

private theorem leaves_eq (h : Rot s t k) : s.leaves = t.leaves := by
  induction h with
  | same hl _ | step hl _ => exact hl
  | trans _ _ h1 h2 => exact h1.trans h2
  | mono _ _ ih => exact ih

private def Walk (m k : ℕ) (s t : Shape) : Prop :=
  ∃ n ≤ k, ∃ F : ℕ → Finset (Finset (Fin (m + 1))),
    (∀ j ≤ n, IsBinaryHierarchy (Finset.univ.erase (Fin.last m)) (F j)) ∧
    F 0 = sets m s ∧ F n = sets m t ∧
    ∀ j < n, ∃ C ∈ F j, ∃ D ∉ F j, F (j + 1) = insert D ((F j).erase C)

private theorem walk_same {m : ℕ} (hs : OnTaxa m s) (he : sets m s = sets m t) :
    Walk m k s t := ⟨0, Nat.zero_le _, fun _ => sets m s, fun _ _ => hs.hierarchy,
      rfl, he, fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem walk_step {m : ℕ} (hs : OnTaxa m s) (ht : OnTaxa m t)
    (h : ∃ A B Z, sets m s = insert A Z ∧ sets m t = insert B Z) : Walk m 1 s t := by
  classical
  by_cases he : sets m s = sets m t
  · exact walk_same hs he
  obtain ⟨A, B, Z, hA, hB⟩ := h
  have hc : (sets m s).card = (sets m t).card := by
    have := IsBinaryHierarchy.card_add_one hs.hierarchy
    have := IsBinaryHierarchy.card_add_one ht.hierarchy
    omega
  have hn : B ∉ sets m s := by
    intro hb
    exact he (Finset.eq_of_subset_of_card_le (show sets m t ⊆ sets m s by
      rw [hB]; exact Finset.insert_subset hb (hA ▸ Finset.subset_insert _ _)) hc.le).symm
  have ha : A ∉ Z := by
    have hb : B ∉ Z := fun hh => hn (hA ▸ Finset.mem_insert_of_mem hh)
    rw [hA, hB, Finset.card_insert_of_notMem hb] at hc
    intro hh
    rw [Finset.insert_eq_of_mem hh] at hc
    omega
  refine ⟨1, le_rfl, fun j => if j = 0 then sets m s else sets m t,
    fun j _ => by dsimp only; split <;> first | exact hs.hierarchy | exact ht.hierarchy,
    rfl, rfl, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact ⟨A, hA ▸ Finset.mem_insert_self _ _, B, hn,
    by change sets m t = insert B ((sets m s).erase A); rw [hA, hB, Finset.erase_insert ha]⟩

private theorem walk_trans {m : ℕ} (h1 : Walk m k s t) (h2 : Walk m j t u) :
    Walk m (k + j) s u := by
  obtain ⟨a, ha, F, hF, h0, hA, hf⟩ := h1
  obtain ⟨b, hb, G, hG, hB, he, hg⟩ := h2
  let H := fun i => if i ≤ a then F i else G (i - a)
  have l : ∀ i ≤ a, H i = F i := fun i hi => ite_eq_left hi
  have r : ∀ i, a ≤ i → H i = G (i - a) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | h
    · simp [H, hA, hB]
    · exact ite_eq_right (not_le.mpr h)
  refine ⟨a+b, by omega, H, ?_, (l _ (Nat.zero_le _)).trans h0, ?_, ?_⟩
  · intro i hi
    rcases le_total i a with hi' | hi'
    · rw [l _ hi']; exact hF _ hi'
    · rw [r _ hi']; exact hG _ (by omega)
  · rw [r _ (by omega), Nat.add_sub_cancel_left, he]
  · intro i hi
    by_cases hi' : i < a
    · rw [l _ hi'.le, l _ hi']; exact hf _ hi'
    · rw [r _ (by omega), r _ (by omega), show i + 1 - a = i - a + 1 by omega]
      exact hg _ (by omega)

private theorem walk {m : ℕ} (h : Rot s t k) (hs : OnTaxa m s) : Walk m k s t := by
  induction h with
  | same _ h => exact walk_same hs (h m)
  | step hl h =>
    exact walk_step hs (by simpa only [OnTaxa, draw, leaves_relabel, ← hl] using hs) (h m)
  | trans h1 _ ih1 ih2 =>
    exact walk_trans (ih1 hs)
      (ih2 (by simpa only [OnTaxa, draw, leaves_relabel, ← h1.leaves_eq] using hs))
  | mono _ h ih =>
    obtain ⟨a, ha, w⟩ := ih hs
    exact ⟨a, ha.trans h, w⟩

-- A path between drawings of two trees on the given taxa bounds their NNI distance.
theorem distance {m : ℕ} {T U : UnrootedBinaryTree (Fin (m + 1))}
    (h : Rot s t k) (hs : OnTaxa m s) (hT : clusterSet T (Fin.last m) = sets m s)
    (hU : clusterSet U (Fin.last m) = sets m t) : NNIDistanceAtMost T U k := by
  obtain ⟨a, ha, F, hF, h0, he, hw⟩ := walk h hs
  obtain ⟨n, S, hn, h1, h2, h3⟩ := nniDistanceAtMost_of_exchanges (Fin.last m) a F hF
    (h0.trans hT.symm) (he.trans hU.symm) hw
  exact ⟨n, S, hn.trans ha, h1, h2, h3⟩

end Rot

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
