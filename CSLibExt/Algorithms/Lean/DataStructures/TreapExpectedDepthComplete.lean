/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Treap
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Randomized Treap Key-Tree Law and Exact Expected Depth

This module proves the randomized treap law and exact expected edge depth theorem of
Seidel and Aragon (*Algorithmica* 16(4–5), 1996, Corollary 4.5 and Theorem 4.7(i)).

For strictly increasing keys $x_0 < \dots < x_{n-1}$ and independent measurable real priorities
$Y_0, \dots, Y_{n-1}$ with a common atomless probability law $\nu$:

1. Almost surely the priorities are pairwise distinct, and their rank permutation $\sigma \in S_n$
   is uniformly distributed over $S_n$.
2. Any valid min-heap treap containing the entries $(x_i, \mathrm{rank}(Y_i))$ has key tree equal
   to the binary search tree built by inserting the keys in order of increasing priority
   (`BinarySearchTree.fromList` on the reverse priority order), hence has the same law as
   `BinarySearchTree.fromList` applied to a uniformly random permutation of the keys.
3. By the ancestor characterization of `edgeDepth` and symmetry over $S_n$, the expected edge
   depth of the $k$-th key (zero-based $k \in \mathrm{Fin}\,n$) in both models equals
   $H_{k+1} + H_{n-k} - 2$.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Treap

/-- Number of priorities strictly smaller than the priority of the indexed key. -/
noncomputable def priorityRank {n : ℕ} (priorities : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => priorities j < priorities i).card

/-- Edge depth of a present key in an ordered key tree; the root has depth zero.
The empty tree is assigned zero. -/
def edgeDepth {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root left right =>
      if key < root then edgeDepth key left + 1
      else if root < key then edgeDepth key right + 1
      else 0

/-! ### Section 1: Deterministic treap-to-BST correspondence and ancestor count -/

private lemma fromList_append_singleton {κ : Type*} [LinearOrder κ]
    (xs : List κ) (r : κ) (hr : r ∉ xs) :
    BinarySearchTree.fromList (xs ++ [r]) =
      BinaryTree.node r
        (BinarySearchTree.fromList (xs.filter fun x => decide (x < r)))
        (BinarySearchTree.fromList (xs.filter fun x => decide (r < x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ r := fun h => hr (by simp [h])
    have hr' : r ∉ xs := fun h => hr (List.mem_cons_of_mem x h)
    rw [List.cons_append, BinarySearchTree.fromList, ih hr', BinarySearchTree.insert]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ r < x := not_lt.mpr hlt.le
      simp [hlt, hnot, BinarySearchTree.fromList]
    · have hnot : ¬ x < r := not_lt.mpr hgt.le
      simp [hgt, hnot, BinarySearchTree.fromList]

private lemma allNodes_iff_memNode {κ ν : Type*} {p : κ → ν → ℕ → Prop} {t : Tree κ ν} :
    Tree.AllNodes p t ↔ ∀ k v pr, Tree.MemNode k v pr t → p k v pr := by
  induction t with
  | empty => simp [Tree.AllNodes, Tree.MemNode]
  | node left key val pr right ihL ihR =>
    simp only [Tree.AllNodes, Tree.MemNode, ihL, ihR]
    constructor
    · rintro ⟨hL, hK, hR⟩ k v q (h | ⟨rfl, rfl, rfl⟩ | h)
      · exact hL k v q h
      · exact hK
      · exact hR k v q h
    · intro h
      exact ⟨fun k v q hm => h k v q (Or.inl hm),
        h key val pr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
        fun k v q hm => h k v q (Or.inr (Or.inr hm))⟩

/-- A valid treap whose entries are `(keys i, (), π i)` for `i ∈ L`, where `L` is sorted in
strictly decreasing order of `π` (so the smallest priority is at the end of `L`), has key tree
equal to `BinarySearchTree.fromList (L.map keys)`. -/
private lemma keyTree_eq_fromList_of_valid {κ : Type*} [LinearOrder κ] {n : ℕ}
    {keys : Fin n → κ} (hkeys : StrictMono keys) {π : Fin n → ℕ}
    (L : List (Fin n)) (hPair : L.Pairwise fun a b => π b < π a)
    (t : Tree κ Unit) (hValid : Tree.Valid t)
    (hMem : ∀ (key : κ) (p : ℕ), Tree.MemNode key () p t ↔
      ∃ i ∈ L, key = keys i ∧ p = π i) :
    Tree.keyTree t = BinarySearchTree.fromList (L.map keys) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L t with
  | _ m ih =>
    cases hL : L using List.reverseRecOn with
    | nil =>
      cases t with
      | empty => simp [Tree.keyTree, BinarySearchTree.fromList]
      | node left k v pr right =>
        exfalso
        have : Tree.MemNode k () pr (.node left k v pr right) := by
          cases v; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        obtain ⟨i, hi, -⟩ := (hMem k pr).mp this
        simp [hL] at hi
    | append_singleton L_init r =>
      subst hL
      have hPair_init : L_init.Pairwise fun a b => π b < π a :=
        (List.pairwise_append.mp hPair).1
      have hr_min : ∀ j ∈ L_init, π r < π j := fun j hj =>
        (List.pairwise_append.mp hPair).2.2 j hj r (List.mem_singleton.mpr rfl)
      have hr_notMem : r ∉ L_init := fun h => lt_irrefl (π r) (hr_min r h)
      have hkr_notMem : keys r ∉ L_init.map keys := by
        rw [List.mem_map]
        rintro ⟨j, hj, heq⟩
        exact hr_notMem (hkeys.injective heq ▸ hj)
      cases t with
      | empty =>
        exfalso
        have : Tree.MemNode (keys r) () (π r) .empty :=
          (hMem (keys r) (π r)).mpr ⟨r, by simp, rfl, rfl⟩
        exact this
      | node left rootKey rootVal rootP right =>
        cases rootVal
        have hRootMem : ∃ i ∈ L_init ++ [r], rootKey = keys i ∧ rootP = π i :=
          (hMem rootKey rootP).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        obtain ⟨i₀, hi₀, rfl, rfl⟩ := hRootMem
        -- Show `i₀ = r` from min-heap order.
        have hi₀_eq : i₀ = r := by
          by_contra hne
          have hi₀_init : i₀ ∈ L_init := by
            simp only [List.mem_append, List.mem_singleton] at hi₀
            exact hi₀.resolve_right hne
          have hrmem : Tree.MemNode (keys r) () (π r) (.node left (keys i₀) () (π i₀) right) :=
            (hMem (keys r) (π r)).mpr ⟨r, by simp, rfl, rfl⟩
          have hle : π i₀ ≤ π r := by
            rcases hrmem with hL | ⟨heq, -, -⟩ | hR
            · exact allNodes_iff_memNode.mp hValid.2.2.2.1 _ () _ hL
            · exact absurd (hkeys.injective heq).symm hne
            · exact allNodes_iff_memNode.mp hValid.2.2.2.2 _ () _ hR
          exact not_lt.mpr hle (hr_min i₀ hi₀_init)
        subst i₀
        -- Split `L_init` into left (`< r`) and right (`> r`).
        let L_left := L_init.filter fun j => decide (j < r)
        let L_right := L_init.filter fun j => decide (r < j)
        have hMem_left : ∀ (key : κ) (p : ℕ), Tree.MemNode key () p left ↔
            ∃ i ∈ L_left, key = keys i ∧ p = π i := by
          intro key p
          constructor
          · intro hm
            have hlt : key < keys r := allNodes_iff_memNode.mp hValid.1.2.2.1 key () p hm
            obtain ⟨i, hi, rfl, rfl⟩ := (hMem key p).mp (Or.inl hm)
            have hir : i < r := hkeys.lt_iff_lt.mp hlt
            have hi_init : i ∈ L_init := by
              simp only [List.mem_append, List.mem_singleton] at hi
              exact hi.resolve_right (ne_of_lt hir)
            exact ⟨i, List.mem_filter.mpr ⟨hi_init, decide_eq_true hir⟩, rfl, rfl⟩
          · rintro ⟨i, hi, rfl, rfl⟩
            obtain ⟨hi_init, hir⟩ := List.mem_filter.mp hi
            have hir' : i < r := of_decide_eq_true hir
            have hm := (hMem (keys i) (π i)).mpr
              ⟨i, List.mem_append_left [r] hi_init, rfl, rfl⟩
            rcases hm with hL | ⟨heq, -, -⟩ | hR
            · exact hL
            · exact absurd (hkeys.injective heq) (ne_of_lt hir')
            · have hgt : keys r < keys i := allNodes_iff_memNode.mp hValid.1.2.2.2 _ () _ hR
              exact absurd (hkeys.lt_iff_lt.mp hgt) (not_lt.mpr hir'.le)
        have hMem_right : ∀ (key : κ) (p : ℕ), Tree.MemNode key () p right ↔
            ∃ i ∈ L_right, key = keys i ∧ p = π i := by
          intro key p
          constructor
          · intro hm
            have hgt : keys r < key := allNodes_iff_memNode.mp hValid.1.2.2.2 key () p hm
            obtain ⟨i, hi, rfl, rfl⟩ := (hMem key p).mp (Or.inr (Or.inr hm))
            have hri : r < i := hkeys.lt_iff_lt.mp hgt
            have hi_init : i ∈ L_init := by
              simp only [List.mem_append, List.mem_singleton] at hi
              exact hi.resolve_right (ne_of_gt hri)
            exact ⟨i, List.mem_filter.mpr ⟨hi_init, decide_eq_true hri⟩, rfl, rfl⟩
          · rintro ⟨i, hi, rfl, rfl⟩
            obtain ⟨hi_init, hri⟩ := List.mem_filter.mp hi
            have hri' : r < i := of_decide_eq_true hri
            have hm := (hMem (keys i) (π i)).mpr
              ⟨i, List.mem_append_left [r] hi_init, rfl, rfl⟩
            rcases hm with hL | ⟨heq, -, -⟩ | hR
            · have hlt : keys i < keys r := allNodes_iff_memNode.mp hValid.1.2.2.1 _ () _ hL
              exact absurd (hkeys.lt_iff_lt.mp hlt) (not_lt.mpr hri'.le)
            · exact absurd (hkeys.injective heq) (ne_of_gt hri')
            · exact hR
        have hlenL : L_left.length < m := by
          rw [← hlen, List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        have hlenR : L_right.length < m := by
          rw [← hlen, List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        have hValidL : Tree.Valid left := ⟨hValid.1.1, hValid.2.1⟩
        have hValidR : Tree.Valid right := ⟨hValid.1.2.1, hValid.2.2.1⟩
        have ihL := ih L_left.length hlenL L_left (hPair_init.filter _) left hValidL hMem_left rfl
        have ihR := ih L_right.length hlenR L_right (hPair_init.filter _)
          right hValidR hMem_right rfl
        rw [Tree.keyTree_node, ihL, ihR, List.map_append, List.map_singleton,
          fromList_append_singleton (L_init.map keys) (keys r) hkr_notMem]
        have hfiltL : (L_init.map keys).filter (fun x => decide (x < keys r)) =
            L_left.map keys := by
          rw [List.filter_map]
          congr 1; ext j
          simp only [Function.comp_def, hkeys.lt_iff_lt, L_left]
        have hfiltR : (L_init.map keys).filter (fun x => decide (keys r < x)) =
            L_right.map keys := by
          rw [List.filter_map]
          congr 1; ext j
          simp only [Function.comp_def, hkeys.lt_iff_lt, L_right]
        rw [hfiltL, hfiltR]

/-- Ancestor predicate on a nodup list `L` of indices (inserted from the end of `L`):
`i ∈ L` is a strict ancestor of `k ∈ L` in `fromList (L.map keys)` iff `i ≠ k` and `i` appears
later in `L` than every `j ∈ L` lying between `i` and `k`. -/
private def IsListAncestor {n : ℕ} (L : List (Fin n)) (i k : Fin n) : Prop :=
  i ∈ L ∧ i ≠ k ∧ ∀ j ∈ L, min i k ≤ j → j ≤ max i k → L.idxOf j ≤ L.idxOf i

private lemma idxOf_filter_le_iff {α : Type*} [DecidableEq α] (p : α → Bool)
    (L : List α) (hnd : L.Nodup) {a b : α}
    (ha : a ∈ L.filter p) (hb : b ∈ L.filter p) :
    (L.filter p).idxOf a ≤ (L.filter p).idxOf b ↔ L.idxOf a ≤ L.idxOf b := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    by_cases hpx : p x = true
    · simp only [List.filter_cons, hpx, ↓reduceIte] at ha hb ⊢
      by_cases hxa : x = a
      · subst hxa; simp [List.idxOf_cons_self]
      · by_cases hxb : x = b
        · subst hxb
          simp only [List.idxOf_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hxa]
          omega
        · have ha' : a ∈ xs.filter p := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
          have hb' : b ∈ xs.filter p := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
          simp only [List.idxOf_cons, beq_iff_eq, hxa, hxb, ↓reduceIte, Nat.add_le_add_iff_right]
          exact ih hnd' ha' hb'
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpxf, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      have hxa : x ≠ a := fun h => by subst h; exact hpx (List.mem_filter.mp ha).2
      have hxb : x ≠ b := fun h => by subst h; exact hpx (List.mem_filter.mp hb).2
      simp only [List.idxOf_cons, beq_iff_eq, hxa, hxb, ↓reduceIte, Nat.add_le_add_iff_right]
      exact ih hnd' ha hb

private lemma idxOf_append_singleton_of_mem {α : Type*} [DecidableEq α]
    (L : List α) (r a : α) (ha : a ∈ L) :
    (L ++ [r]).idxOf a = L.idxOf a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      simp [List.idxOf_cons_ne _ hxa, ih ha']

private lemma idxOf_append_singleton_self {α : Type*} [DecidableEq α]
    (L : List α) (r : α) (hr : r ∉ L) :
    (L ++ [r]).idxOf r = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxr : x ≠ r := fun h => hr (by simp [h])
    have hr' : r ∉ xs := fun h => hr (List.mem_cons_of_mem x h)
    simp [List.idxOf_cons_ne _ hxr, ih hr']

open Classical in
/-- Exact ancestor characterization of `edgeDepth` for `BinarySearchTree.fromList (L.map keys)`. -/
private lemma edgeDepth_fromList_eq_card_ancestors {κ : Type*} [LinearOrder κ] {n : ℕ}
    {keys : Fin n → κ} (hkeys : StrictMono keys)
    (L : List (Fin n)) (hnd : L.Nodup) (k : Fin n) (hk : k ∈ L) :
    edgeDepth (keys k) (BinarySearchTree.fromList (L.map keys)) =
      (Finset.univ.filter fun i => IsListAncestor L i k).card := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    cases hL : L using List.reverseRecOn with
    | nil => simp [hL] at hk
    | append_singleton L_init r =>
      subst hL
      have hnd_init : L_init.Nodup := (List.nodup_append.mp hnd).1
      have hr_notMem : r ∉ L_init := fun h =>
        (List.nodup_append.mp hnd).2.2 r h r (List.mem_singleton.mpr rfl) rfl
      have hkr_notMem : keys r ∉ L_init.map keys := by
        rw [List.mem_map]
        rintro ⟨j, hj, heq⟩
        exact hr_notMem (hkeys.injective heq ▸ hj)
      rw [List.map_append, List.map_singleton,
        fromList_append_singleton (L_init.map keys) (keys r) hkr_notMem, edgeDepth]
      have hfiltL : (L_init.map keys).filter (fun x => decide (x < keys r)) =
          (L_init.filter fun j => decide (j < r)).map keys := by
        rw [List.filter_map]; congr 1; ext j
        simp only [Function.comp_def, hkeys.lt_iff_lt]
      have hfiltR : (L_init.map keys).filter (fun x => decide (keys r < x)) =
          (L_init.filter fun j => decide (r < j)).map keys := by
        rw [List.filter_map]; congr 1; ext j
        simp only [Function.comp_def, hkeys.lt_iff_lt]
      rw [hfiltL, hfiltR]
      rcases lt_trichotomy k r with hlt | rfl | hgt
      · -- Case `k < r`: recurse into `L_left`, plus `r` itself as an ancestor.
        have hlt_k : keys k < keys r := hkeys hlt
        rw [ite_eq_left hlt_k]
        let L_left := L_init.filter fun j => decide (j < r)
        have hk_init : k ∈ L_init := by
          simp only [List.mem_append, List.mem_singleton] at hk
          exact hk.resolve_right (ne_of_lt hlt)
        have hk_left : k ∈ L_left := List.mem_filter.mpr ⟨hk_init, decide_eq_true hlt⟩
        have hlen_left : L_left.length < m := by
          rw [← hlen, List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        rw [ih L_left.length hlen_left L_left (hnd_init.filter _) hk_left rfl]
        have hr_anc : IsListAncestor (L_init ++ [r]) r k := by
          refine ⟨by simp, ne_of_gt hlt, fun j hj _ _ => ?_⟩
          rw [idxOf_append_singleton_self L_init r hr_notMem]
          rcases List.mem_append.mp hj with hj_init | hj_r
          · rw [idxOf_append_singleton_of_mem L_init r j hj_init]
            exact (List.idxOf_lt_length_of_mem hj_init).le
          · rw [List.mem_singleton.mp hj_r, idxOf_append_singleton_self L_init r hr_notMem]
        have hset_eq : (Finset.univ.filter fun i => IsListAncestor (L_init ++ [r]) i k) =
            insert r (Finset.univ.filter fun i => IsListAncestor L_left i k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hi_mem, hne, hmax⟩
            by_cases hir : i = r
            · exact Or.inl hir
            · right
              have hi_init : i ∈ L_init := (List.mem_append.mp hi_mem).resolve_right
                (by simpa using hir)
              have hi_lt_r : i < r := by
                by_contra hge; push Not at hge
                have hri : r < i := lt_of_le_of_ne hge (Ne.symm hir)
                have hle := hmax r (by simp)
                  (by simp [hlt.le])
                  (by simp [hri.le])
                rw [idxOf_append_singleton_self L_init r hr_notMem,
                  idxOf_append_singleton_of_mem L_init r i hi_init] at hle
                exact not_lt.mpr hle (List.idxOf_lt_length_of_mem hi_init)
              have hi_left : i ∈ L_left := List.mem_filter.mpr ⟨hi_init, decide_eq_true hi_lt_r⟩
              refine ⟨hi_left, hne, fun j hj hlo hhi => ?_⟩
              have hj_init : j ∈ L_init := (List.mem_filter.mp hj).1
              have hle := hmax j (List.mem_append_left [r] hj_init) hlo hhi
              rw [idxOf_append_singleton_of_mem L_init r j hj_init,
                idxOf_append_singleton_of_mem L_init r i hi_init] at hle
              exact (idxOf_filter_le_iff _ L_init hnd_init hj hi_left).mpr hle
          · rintro (rfl | ⟨hi_left, hne, hmax⟩)
            · exact hr_anc
            · obtain ⟨hi_init, hi_lt_d⟩ := List.mem_filter.mp hi_left
              have hi_lt : i < r := of_decide_eq_true hi_lt_d
              refine ⟨List.mem_append_left [r] hi_init, hne, fun j hj hlo hhi => ?_⟩
              have hj_lt : j < r := lt_of_le_of_lt hhi (max_lt hi_lt hlt)
              have hj_init : j ∈ L_init := (List.mem_append.mp hj).resolve_right
                (by simp [ne_of_lt hj_lt])
              have hj_left : j ∈ L_left := List.mem_filter.mpr ⟨hj_init, decide_eq_true hj_lt⟩
              rw [idxOf_append_singleton_of_mem L_init r j hj_init,
                idxOf_append_singleton_of_mem L_init r i hi_init]
              exact (idxOf_filter_le_iff _ L_init hnd_init hj_left hi_left).mp
                (hmax j hj_left hlo hhi)
        have hr_not_in : r ∉ Finset.univ.filter (fun i => IsListAncestor L_left i k) := by
          simp [IsListAncestor, L_left, hr_notMem]
        rw [hset_eq, Finset.card_insert_of_notMem hr_not_in]
      · -- Case `k = r`: root has depth `0` and no strict ancestors.
        simp only [lt_irrefl, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i - ⟨hi_mem, hne, hmax⟩
        have hi_init : i ∈ L_init := (List.mem_append.mp hi_mem).resolve_right (by simpa using hne)
        have hle := hmax k (by simp) (min_le_right i k) (le_max_right i k)
        rw [idxOf_append_singleton_self L_init k hr_notMem,
          idxOf_append_singleton_of_mem L_init k i hi_init] at hle
        exact not_lt.mpr hle (List.idxOf_lt_length_of_mem hi_init)
      · -- Case `r < k`: symmetric to `k < r`.
        have hgt_k : keys r < keys k := hkeys hgt
        have hnot_k : ¬ keys k < keys r := not_lt.mpr hgt_k.le
        rw [ite_eq_right hnot_k, ite_eq_left hgt_k]
        let L_right := L_init.filter fun j => decide (r < j)
        have hk_init : k ∈ L_init := by
          simp only [List.mem_append, List.mem_singleton] at hk
          exact hk.resolve_right (ne_of_gt hgt)
        have hk_right : k ∈ L_right := List.mem_filter.mpr ⟨hk_init, decide_eq_true hgt⟩
        have hlen_right : L_right.length < m := by
          rw [← hlen, List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        rw [ih L_right.length hlen_right L_right (hnd_init.filter _) hk_right rfl]
        have hr_anc : IsListAncestor (L_init ++ [r]) r k := by
          refine ⟨by simp, ne_of_lt hgt, fun j hj _ _ => ?_⟩
          rw [idxOf_append_singleton_self L_init r hr_notMem]
          rcases List.mem_append.mp hj with hj_init | hj_r
          · rw [idxOf_append_singleton_of_mem L_init r j hj_init]
            exact (List.idxOf_lt_length_of_mem hj_init).le
          · rw [List.mem_singleton.mp hj_r, idxOf_append_singleton_self L_init r hr_notMem]
        have hset_eq : (Finset.univ.filter fun i => IsListAncestor (L_init ++ [r]) i k) =
            insert r (Finset.univ.filter fun i => IsListAncestor L_right i k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hi_mem, hne, hmax⟩
            by_cases hir : i = r
            · exact Or.inl hir
            · right
              have hi_init : i ∈ L_init := (List.mem_append.mp hi_mem).resolve_right
                (by simpa using hir)
              have hr_lt_i : r < i := by
                by_contra hle_ir; push Not at hle_ir
                have hir' : i < r := lt_of_le_of_ne hle_ir hir
                have hle := hmax r (by simp)
                  (by simp [min_eq_left (hir'.trans hgt).le, hir'.le])
                  (by simp [max_eq_right (hir'.trans hgt).le, hgt.le])
                rw [idxOf_append_singleton_self L_init r hr_notMem,
                  idxOf_append_singleton_of_mem L_init r i hi_init] at hle
                exact not_lt.mpr hle (List.idxOf_lt_length_of_mem hi_init)
              have hi_right : i ∈ L_right := List.mem_filter.mpr ⟨hi_init, decide_eq_true hr_lt_i⟩
              refine ⟨hi_right, hne, fun j hj hlo hhi => ?_⟩
              have hj_init : j ∈ L_init := (List.mem_filter.mp hj).1
              have hle := hmax j (List.mem_append_left [r] hj_init) hlo hhi
              rw [idxOf_append_singleton_of_mem L_init r j hj_init,
                idxOf_append_singleton_of_mem L_init r i hi_init] at hle
              exact (idxOf_filter_le_iff _ L_init hnd_init hj hi_right).mpr hle
          · rintro (rfl | ⟨hi_right, hne, hmax⟩)
            · exact hr_anc
            · obtain ⟨hi_init, hri_d⟩ := List.mem_filter.mp hi_right
              have hri : r < i := of_decide_eq_true hri_d
              refine ⟨List.mem_append_left [r] hi_init, hne, fun j hj hlo hhi => ?_⟩
              have hj_gt : r < j := lt_of_lt_of_le (lt_min hri hgt) hlo
              have hj_init : j ∈ L_init := (List.mem_append.mp hj).resolve_right
                (by simp [ne_of_gt hj_gt])
              have hj_right : j ∈ L_right := List.mem_filter.mpr ⟨hj_init, decide_eq_true hj_gt⟩
              rw [idxOf_append_singleton_of_mem L_init r j hj_init,
                idxOf_append_singleton_of_mem L_init r i hi_init]
              exact (idxOf_filter_le_iff _ L_init hnd_init hj_right hi_right).mp
                (hmax j hj_right hlo hhi)
        have hr_not_in : r ∉ Finset.univ.filter (fun i => IsListAncestor L_right i k) := by
          simp [IsListAncestor, L_right, hr_notMem]
        rw [hset_eq, Finset.card_insert_of_notMem hr_not_in]

/-! ### Section 2: Expected edge depth under uniform random permutations -/

private lemma card_perm_argmax_on_finset {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    S.card * (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
      ∀ j ∈ S, τ j ≤ τ i).card = Nat.factorial n := by
  classical
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Disjoint (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ j ≤ τ a)
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ j ≤ τ b) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro τ hτa hτb
    have h1 : τ b ≤ τ a := (Finset.mem_filter.mp hτa).2 b hb
    have h2 : τ a ≤ τ b := (Finset.mem_filter.mp hτb).2 a ha
    exact hab (τ.injective (le_antisymm h2 h1))
  have hcard_eq : ∀ a ∈ S,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ j ≤ τ a).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ j ≤ τ i).card := by
    intro a ha
    refine Finset.card_bij (fun τ _ => τ * Equiv.swap a i) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro j hj
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hmem : Equiv.swap a i j ∈ S := by
        by_cases hja : j = a
        · subst hja; simpa using hi
        · by_cases hji : j = i
          · subst hji; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hja hji]
      exact hτ _ hmem
    · intro τ₁ _ τ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * Equiv.swap a i, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hmem : Equiv.swap a i j ∈ S := by
        by_cases hja : j = a
        · subst hja; simpa using hi
        · by_cases hji : j = i
          · subst hji; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hja hji]
      exact hσ _ hmem
  have hcover : (S.biUnion fun a =>
      Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ j ≤ τ a) = Finset.univ := by
    ext τ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image τ ⟨i, hi⟩
    exact ⟨a, ha, hmax⟩
  have hsum := Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)
  rw [hcover, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

private lemma harmonic_eq_sum_Ico {m : ℕ} (hm : 1 ≤ m) :
    (harmonic m : ℚ) - 1 = ∑ d ∈ Finset.Ico 1 m, ((d + 1 : ℕ) : ℚ)⁻¹ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · simp [harmonic]
    · rw [harmonic_succ, Finset.sum_Ico_succ_top hmp]
      have := ih hmp
      push_cast at this ⊢
      linarith

/-- Exact expected edge depth of `keys k` in `BinarySearchTree.fromList` under a uniformly random
permutation of `List.ofFn keys`. -/
private lemma expectedTime_edgeDepth_uniformPermutation {κ : Type*} [LinearOrder κ]
    {n : ℕ} (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys) (k : Fin n) :
    TimeM.expectedTime
      (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
        : TimeM ℕ Unit))
      (TimeM.uniformPermutation (List.ofFn keys)) =
      ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) := by
  classical
  rw [TimeM.expectedTime_uniformPermutation]
  have hlen : (List.ofFn keys).length = n := List.length_ofFn
  -- Reindex from `Perm (Fin (List.ofFn keys).length)` to `Perm (Fin n)`.
  let eFin : Fin (List.ofFn keys).length ≃ Fin n := finCongr hlen
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin (List.ofFn keys).length),
        (edgeDepth (keys k) (BinarySearchTree.fromList
          (List.ofFn fun p => (List.ofFn keys).get (σ p))) : ℝ≥0∞)) =
      ∑ τ : Equiv.Perm (Fin n),
        (edgeDepth (keys k) (BinarySearchTree.fromList
          ((List.ofFn τ).map keys)) : ℝ≥0∞) := by
    refine Fintype.sum_equiv (Equiv.permCongr eFin) _ _ fun σ => ?_
    congr 3
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, Function.comp_def, Equiv.permCongr_apply,
      eFin, finCongr_symm, finCongr_apply, List.get_eq_getElem]
    congr 1
  rw [hsum_eq, hlen]
  -- Expand `edgeDepth` via `edgeDepth_fromList_eq_card_ancestors`.
  have hdepth_perm : ∀ τ : Equiv.Perm (Fin n),
      edgeDepth (keys k) (BinarySearchTree.fromList ((List.ofFn τ).map keys)) =
        (Finset.univ.filter fun i : Fin n =>
          i ≠ k ∧ ∀ j : Fin n, min i k ≤ j → j ≤ max i k → τ.symm j ≤ τ.symm i).card := by
    intro τ
    have hnd : (List.ofFn τ).Nodup := List.nodup_ofFn.mpr τ.injective
    have hk_mem : k ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨τ.symm k, by simp⟩
    rw [edgeDepth_fromList_eq_card_ancestors hkeys (List.ofFn τ) hnd k hk_mem]
    congr 1; ext i
    have hi_mem : i ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨τ.symm i, by simp⟩
    have hidx : ∀ a : Fin n, (List.ofFn τ).idxOf a = (τ.symm a).val := by
      intro a
      have ha_mem : a ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨τ.symm a, by simp⟩
      have hlt : (List.ofFn τ).idxOf a < (List.ofFn τ).length := List.idxOf_lt_length_of_mem ha_mem
      have hget : (List.ofFn τ)[(List.ofFn τ).idxOf a]'hlt = a := List.getElem_idxOf hlt
      have hget2 : (List.ofFn τ)[(τ.symm a).val]'(by simp) = a := by simp
      exact (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hget2.symm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [IsListAncestor, hi_mem, true_and]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    have hj_mem : j ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨τ.symm j, by simp⟩
    simp only [hj_mem, true_imp_iff, hidx, Fin.le_iff_val_le_val]
  -- Compute the sum in `ℚ`, then embed to `ℝ≥0∞`.
  have hQ : ((Nat.factorial n : ℚ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin n),
        ((edgeDepth (keys k) (BinarySearchTree.fromList ((List.ofFn τ).map keys)) : ℕ) : ℚ)) =
      harmonic (k.val + 1) + harmonic (n - k.val) - 2 := by
    simp_rw [hdepth_perm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      Finset.sum_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin n,
        (Nat.factorial n : ℚ)⁻¹ *
          (∑ τ : Equiv.Perm (Fin n),
            if i ≠ k ∧ ∀ j : Fin n, min i k ≤ j → j ≤ max i k → τ.symm j ≤ τ.symm i
            then (1 : ℚ) else 0) =
          if i = k then 0 else (((max i k).val - (min i k).val + 1 : ℕ) : ℚ)⁻¹ := by
      intro i
      by_cases hik : i = k
      · simp [hik]
      · rw [ite_eq_right hik]
        have hrew : (∑ τ : Equiv.Perm (Fin n),
            if i ≠ k ∧ ∀ j : Fin n, min i k ≤ j → j ≤ max i k → τ.symm j ≤ τ.symm i
            then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              ∀ j ∈ Finset.Icc (min i k) (max i k), τ j ≤ τ i).card : ℚ) := by
          have h1 : (∑ τ : Equiv.Perm (Fin n),
              if i ≠ k ∧ ∀ j : Fin n, min i k ≤ j → j ≤ max i k → τ.symm j ≤ τ.symm i
              then (1 : ℚ) else 0) =
              ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
                ∀ j ∈ Finset.Icc (min i k) (max i k), τ.symm j ≤ τ.symm i).card : ℚ) := by
            simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
              Finset.mem_Icc, ne_eq, hik, not_false_eq_true, true_and, and_imp, Nat.cast_ite,
              Nat.cast_zero]
          rw [h1]
          congr 1
          refine Finset.card_bij (fun τ _ => τ.symm) ?_ ?_ ?_
          · intro τ hτ; simpa using hτ
          · intro τ₁ _ τ₂ _ h; exact Equiv.symm_bijective.injective h
          · intro σ hσ; exact ⟨σ.symm, by simpa using hσ, Equiv.symm_symm σ⟩
        rw [hrew]
        have hcard := card_perm_argmax_on_finset (Finset.Icc (min i k) (max i k))
          (Finset.mem_Icc.mpr ⟨min_le_left i k, le_max_left i k⟩)
        have hIcc : (Finset.Icc (min i k) (max i k)).card = (max i k).val - (min i k).val + 1 := by
          rw [Fin.card_Icc]
          have hle : (min i k).val ≤ (max i k).val := min_le_max
          omega
        rw [hIcc] at hcard
        have hfac_ne : (Nat.factorial n : ℚ) ≠ 0 := by positivity
        have hS_ne : (((max i k).val - (min i k).val + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hcardQ : (((max i k).val - (min i k).val + 1 : ℕ) : ℚ) *
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              ∀ j ∈ Finset.Icc (min i k) (max i k), τ j ≤ τ i).card : ℚ) =
            (Nat.factorial n : ℚ) := by exact_mod_cast hcard
        field_simp [hfac_ne, hS_ne]
        linarith
    rw [Finset.mul_sum]
    simp_rw [hterm]
    -- Split `Fin n` into `i < k`, `i = k`, and `k < i`.
    have hsplit : (∑ i : Fin n,
        if i = k then (0 : ℚ) else (((max i k).val - (min i k).val + 1 : ℕ) : ℚ)⁻¹) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), ((k.val - i.val + 1 : ℕ) : ℚ)⁻¹) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), ((i.val - k.val + 1 : ℕ) : ℚ)⁻¹) := by
      have hunion : (Finset.univ.filter fun i : Fin n => i ≠ k) =
          (Finset.univ.filter fun i : Fin n => i < k) ∪
            (Finset.univ.filter fun i : Fin n => k < i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i < k)
          (Finset.univ.filter fun i : Fin n => k < i) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact not_lt.mpr (Finset.mem_filter.mp h1).2.le (Finset.mem_filter.mp h2).2
      rw [← Finset.sum_filter_ne_zero, Finset.sum_congr (show
        (Finset.univ.filter fun i : Fin n =>
          (if i = k then (0 : ℚ) else (((max i k).val - (min i k).val + 1 : ℕ) : ℚ)⁻¹) ≠ 0) =
        (Finset.univ.filter fun i : Fin n => i ≠ k) by
        ext i; by_cases h : i = k
        · simp [h]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
          exact ⟨fun _ => h, fun _ =>
            inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))⟩) (fun _ _ => rfl),
        hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < k := (Finset.mem_filter.mp hi).2
        simp [ne_of_lt hlt, max_eq_right hlt.le, min_eq_left hlt.le]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hgt : k < i := (Finset.mem_filter.mp hi).2
        simp [ne_of_gt hgt, max_eq_left hgt.le, min_eq_right hgt.le]
    rw [hsplit]
    have hleft : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k),
        ((k.val - i.val + 1 : ℕ) : ℚ)⁻¹) = (harmonic (k.val + 1) : ℚ) - 1 := by
      rw [harmonic_eq_sum_Ico (Nat.succ_pos _)]
      refine Finset.sum_bij (fun i _ => k.val - i.val) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt : i.val < k.val := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.val < k.val := (Finset.mem_filter.mp hi₁).2
        have h2 : i₂.val < k.val := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
        refine ⟨⟨k.val - d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change k.val - d < k.val; omega
        · simp only; omega
      · intro _ _; rfl
    have hright : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i),
        ((i.val - k.val + 1 : ℕ) : ℚ)⁻¹) = (harmonic (n - k.val) : ℚ) - 1 := by
      rw [harmonic_eq_sum_Ico (Nat.sub_pos_of_lt k.isLt)]
      refine Finset.sum_bij (fun i _ => i.val - k.val) ?_ ?_ ?_ ?_
      · intro i hi
        have hgt : k.val < i.val := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : k.val < i₁.val := (Finset.mem_filter.mp hi₁).2
        have h2 : k.val < i₂.val := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
        refine ⟨⟨k.val + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change k.val < k.val + d; omega
        · simp only; omega
      · intro _ _; rfl
    rw [hleft, hright]; ring
  -- Lift equality from `ℚ` to `ℝ≥0∞`.
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  rw [← hQ]
  push_cast
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hfac_pos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ENNReal.ofReal_natCast]

/-! ### Section 3: Atomless i.i.d. priorities and uniform rank permutation -/

private lemma ae_injective_of_iIndepFun_noAtoms
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => priorities i ω) := by
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ ω ∂μ, priorities i ω ≠ priorities j ω := by
    intro i j hij
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    have heq : {x | priorities i x ≠ priorities j x}ᶜ =
        (fun ω => (priorities i ω, priorities j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω; simp
    rw [heq]
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_diagonal.measurableSet
    have hind := hIndependent.indepFun hij
    have hmap : MeasureTheory.Measure.map (fun ω => (priorities i ω, priorities j ω)) μ =
        ν.prod ν := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hMeasurable i).aemeasurable (hMeasurable j).aemeasurable).mp hind, hLaw i, hLaw j]
    rw [← MeasureTheory.Measure.map_apply ((hMeasurable i).prodMk (hMeasurable j)) hdiag_meas,
      hmap, MeasureTheory.Measure.prod_apply hdiag_meas]
    have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
      ext y; simp [eq_comm]
    have hsec : ∀ x : ℝ, ν {x} = 0 := fun x => by
      by_contra hne
      obtain ⟨t, ht_sub, _, ht_pos, ht_lt⟩ :=
        MeasureTheory.NoAtoms.exists_measurable_subset_lt (measurableSet_singleton x)
          (pos_iff_ne_zero.mpr hne)
      rcases Set.subset_singleton_iff_eq.mp ht_sub with rfl | rfl
      · simp at ht_pos
      · exact lt_irrefl _ ht_lt
    simp [hpre, hsec]
  have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin n, i ≠ j → priorities i ω ≠ priorities j ω :=
    MeasureTheory.ae_all_iff.mpr fun i =>
      MeasureTheory.ae_all_iff.mpr fun j => by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h => absurd hij h
        · filter_upwards [hpair i j hij] with ω hω _
          exact hω
  filter_upwards [hall] with ω hω i j heq
  by_contra hne
  exact hω i j hne heq

/-- The cone of tuples `x : Fin n → ℝ` whose strict order matches `σ : Equiv.Perm (Fin n)`. -/
private def orderCone {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i j : Fin n, σ i < σ j → x i < x j}

private lemma measurableSet_orderCone {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (orderCone σ) := by
  have heq : orderCone σ = ⋂ (i : Fin n) (j : Fin n),
      if σ i < σ j then {x : Fin n → ℝ | x i < x j} else Set.univ := by
    ext x
    simp only [orderCone, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : σ i < σ j <;> simp [h]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : σ i < σ j
  · rw [ite_eq_left h]
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · rw [ite_eq_right h]; exact MeasurableSet.univ

private lemma priorityRank_eq_of_mem_orderCone {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → ℝ} (hx : x ∈ orderCone σ) (i : Fin n) :
    priorityRank x i = (σ i).val := by
  classical
  unfold priorityRank
  have hfilt : (Finset.univ.filter fun j : Fin n => x j < x i) =
      Finset.univ.filter fun j : Fin n => σ j < σ i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      rcases lt_trichotomy (σ j) (σ i) with h | h | h
      · exact h
      · exact absurd (σ.injective h ▸ hlt) (lt_irrefl _)
      · exact absurd (hx i j h) (not_lt.mpr hlt.le)
    · exact hx j i
  rw [hfilt]
  have hbij : (Finset.univ.filter fun j : Fin n => σ j < σ i).card =
      (Finset.univ.filter fun r : Fin n => r < σ i).card :=
    Finset.card_bij (fun j _ => σ j) (fun j hj => by simpa using hj)
      (fun _ _ _ _ h => σ.injective h)
      (fun r hr => ⟨σ.symm r, by simpa using hr, by simp⟩)
  rw [hbij]
  have hcard : (Finset.univ.filter fun r : Fin n => r < σ i).card = (σ i).val := by
    have : (Finset.univ.filter fun r : Fin n => r < σ i) = Finset.Iio (σ i) := by
      ext r; simp
    rw [this, Fin.card_Iio]
  exact hcard

private lemma exists_orderCone_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), x ∈ orderCone σ := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort x
  refine ⟨τ.symm, fun i j hij => ?_⟩
  have hmono : StrictMono (x ∘ τ) := (Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp τ.injective)
  have h1 := hmono hij
  simpa [Function.comp_def] using h1

private lemma disjoint_orderCone {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} (hne : σ₁ ≠ σ₂) :
    Disjoint (orderCone σ₁) (orderCone σ₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  ext i
  rw [← priorityRank_eq_of_mem_orderCone hx1 i, ← priorityRank_eq_of_mem_orderCone hx2 i]

/-- Each strict priority ordering `orderCone σ` has probability `(n!)⁻¹` under i.i.d. atomless
real priorities. -/
private lemma measure_orderCone_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (σ : Equiv.Perm (Fin n)) :
    μ ((fun ω i => priorities i ω) ⁻¹' orderCone σ) = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  let X : Ω → Fin n → ℝ := fun ω i => priorities i ω
  have hX_meas : Measurable X := Measurable.of_eval hMeasurable
  have hX_law : MeasureTheory.Measure.map X μ = MeasureTheory.Measure.pi (fun _ : Fin n => ν) := by
    have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hMeasurable i).aemeasurable)).mp hIndependent
    simpa [X, hLaw] using h1
  have hEq_one : ∀ τ : Equiv.Perm (Fin n),
      μ (X ⁻¹' orderCone τ) = μ (X ⁻¹' orderCone 1) := by
    intro τ
    rw [← MeasureTheory.Measure.map_apply hX_meas (measurableSet_orderCone τ),
      ← MeasureTheory.Measure.map_apply hX_meas (measurableSet_orderCone 1), hX_law]
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => ν) τ
    have hpre : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ ⁻¹' orderCone 1 =
        orderCone τ := by
      ext x
      simp only [Set.mem_preimage, orderCone, Set.mem_ofPred_eq, Equiv.Perm.one_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      constructor
      · intro h i j hij
        simpa [Equiv.piCongrLeft_apply] using h (τ i) (τ j) hij
      · intro h a b hab
        have h1 := h (τ.symm a) (τ.symm b) (by simpa using hab)
        simpa [Equiv.piCongrLeft_apply] using h1
    rw [← hpre, hmp.measure_preimage (measurableSet_orderCone 1).nullMeasurableSet]
  have hcover : μ (⋃ τ : Equiv.Perm (Fin n), X ⁻¹' orderCone τ) = 1 := by
    have hae := ae_injective_of_iIndepFun_noAtoms μ ν priorities hMeasurable hLaw hIndependent
    have hsub : {ω | Function.Injective (X ω)} ⊆ ⋃ τ : Equiv.Perm (Fin n), X ⁻¹' orderCone τ := by
      intro ω hω
      obtain ⟨τ, hτ⟩ := exists_orderCone_of_injective hω
      exact Set.mem_iUnion.mpr ⟨τ, hτ⟩
    have h1 : μ {ω | Function.Injective (X ω)} = 1 := by
      have hmeas : MeasurableSet {ω | Function.Injective (X ω)} := by
        have : {ω | Function.Injective (X ω)} =
            ⋃ τ : Equiv.Perm (Fin n), X ⁻¹' orderCone τ := by
          ext ω; constructor
          · exact fun h => hsub h
          · rintro ⟨_, ⟨τ, rfl⟩, hτ⟩ i j hij
            by_contra hne
            rcases lt_or_gt_of_ne (τ.injective.ne hne) with h | h
            · exact ne_of_lt (hτ i j h) hij
            · exact ne_of_gt (hτ j i h) hij
        rw [this]
        exact MeasurableSet.iUnion fun τ => hX_meas (measurableSet_orderCone τ)
      have huniv : μ {ω | Function.Injective (X ω)} + μ {ω | Function.Injective (X ω)}ᶜ = 1 := by
        rw [MeasureTheory.measure_add_measure_compl hmeas, MeasureTheory.measure_univ]
      have hcompl : μ {ω | Function.Injective (X ω)}ᶜ = 0 := MeasureTheory.ae_iff.mp hae
      rw [hcompl, add_zero] at huniv
      exact huniv
    exact le_antisymm (MeasureTheory.prob_le_one) (h1 ▸ MeasureTheory.measure_mono hsub)
  have hsum : (∑ τ : Equiv.Perm (Fin n), μ (X ⁻¹' orderCone τ)) = 1 := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun τ₁ _ τ₂ _ hne => (disjoint_orderCone hne).preimage X)
      (fun τ _ => hX_meas (measurableSet_orderCone τ))]
    have heq : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), X ⁻¹' orderCone τ) =
        ⋃ τ : Equiv.Perm (Fin n), X ⁻¹' orderCone τ := by
      ext ω; simp
    rw [heq, hcover]
  simp_rw [hEq_one] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hEq_one σ]
  have hfac_ne0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hfac_top : (Nat.factorial n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc μ (X ⁻¹' orderCone 1)
      = (Nat.factorial n : ℝ≥0∞)⁻¹ * ((Nat.factorial n : ℝ≥0∞) * μ (X ⁻¹' orderCone 1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul]
    _ = (Nat.factorial n : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

/-! ### Section 4: Main theorem (`key_tree_law_and_expected_depth`) -/

/-- **Treap law and exact expected edge depth.** For strictly increasing keys and
independent measurable real priorities with a common atomless probability law, a valid
min-heap treap containing exactly those keys with their priority ranks has the same key-tree
law as insertion in uniformly random order. Ranking preserves the priority comparisons
almost surely; atomlessness expresses the continuous-distribution assumption and makes ties
null. The supplied tree is any realization of this rank representation, with invariants and
entries required almost everywhere.

For the one-based key index `k.val + 1`, the expected number of edges from the root is
`H_(k.val + 1) + H_(n - k.val) - 2` in both models, where `harmonic` is the harmonic sum.
Expectations are in `ℝ≥0∞`; the finite rational formula is embedded using `ENNReal.ofReal`.
The `TimeM` annotation records edge depth alone. `BinarySearchTree.fromList` inserts from
the end of its list; reversing a uniform rearrangement preserves its law.

Source: R. Seidel and C. R. Aragon, *Randomized Search Trees*, Algorithmica 16(4–5),
464–497 (1996), ancestor lemma and §4.1, Corollary 4.5 and Theorem 4.7(i).
https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf
The source's ancestor count includes the key itself and uses the opposite heap convention;
edge depth excludes the key, and reversing a uniform priority order preserves its law. -/
theorem key_tree_law_and_expected_depth
    {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (trees : Ω → Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin n, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i) :
    (∀ tree : BinaryTree κ,
      μ {ω | Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree) ∧
    (∀ k : Fin n,
      (∫⁻ ω, (edgeDepth (keys k) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) ∧
      TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ)) := by
  classical
  let X : Ω → Fin n → ℝ := fun ω i => priorities i ω
  have hX_meas : Measurable X := Measurable.of_eval hMeasurable
  -- Bijection `Φ : Perm (Fin n) ≃ Perm (Fin n)` mapping rank permutation `σ` to the
  -- reverse-insertion permutation `p ↦ σ.symm (Fin.rev p)`.
  let Φ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulLeft Fin.revPerm)
  -- Wait: `(Φ σ) p = (Fin.revPerm * σ.symm) p` vs `(σ.symm * Fin.revPerm) p = σ.symm (Fin.rev p)`.
  -- Use `Equiv.mulRight Fin.revPerm` so `(Φ' σ) p = σ.symm (Fin.rev p)`!
  let Φ' : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulRight Fin.revPerm)
  have hΦ'_apply : ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n), Φ' σ p = σ.symm (Fin.rev p) := by
    intro σ p; rfl
  -- Deterministic key tree on `orderCone σ`:
  let bstOfPerm (τ : Equiv.Perm (Fin n)) : BinaryTree κ :=
    BinarySearchTree.fromList ((List.ofFn τ).map keys)
  have hkeyTree_on_cone : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm (Fin n),
      X ω ∈ orderCone σ → Tree.keyTree (trees ω) = bstOfPerm (Φ' σ) := by
    filter_upwards [hValid, hEntries] with ω hV hE σ hσ
    have hPair : (List.ofFn (Φ' σ)).Pairwise (fun a b => (σ b).val < (σ a).val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn, hΦ'_apply, Equiv.apply_symm_apply]
      have hrev : Fin.rev (⟨j, by simpa using hj⟩ : Fin n) <
          Fin.rev (⟨i, by simpa using hi⟩ : Fin n) := Fin.rev_lt_rev.mpr hij
      exact hrev
    refine keyTree_eq_fromList_of_valid hkeys (List.ofFn (Φ' σ)) hPair (trees ω) hV ?_
    intro key p
    rw [hE key p]
    constructor
    · rintro ⟨i, rfl, rfl⟩
      refine ⟨i, List.mem_ofFn.mpr ⟨(Φ' σ).symm i, by simp⟩, rfl, ?_⟩
      exact priorityRank_eq_of_mem_orderCone hσ i
    · rintro ⟨i, -, rfl, rfl⟩
      exact ⟨i, rfl, (priorityRank_eq_of_mem_orderCone hσ i).symm⟩
  have hae_inj := ae_injective_of_iIndepFun_noAtoms μ ν priorities hMeasurable hLaw hIndependent
  have hlaw : ∀ tree : BinaryTree κ,
      μ {ω | Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree := by
    intro tree
    let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => bstOfPerm (Φ' σ) = tree
    have hae_eq : {ω | Tree.keyTree (trees ω) = tree} =ᵐ[μ]
        ⋃ σ ∈ S, X ⁻¹' orderCone σ := by
      filter_upwards [hkeyTree_on_cone, hae_inj] with ω hkt hinj
      simp only [Set.mem_iUnion, Set.mem_preimage, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      obtain ⟨σ₀, hσ₀⟩ := exists_orderCone_of_injective hinj
      exact ⟨fun heq => ⟨σ₀, (hkt σ₀ hσ₀).symm.trans heq, hσ₀⟩,
        fun ⟨σ, hbst, hσ⟩ => (hkt σ hσ).trans hbst⟩
    rw [MeasureTheory.measure_congr hae_eq,
      MeasureTheory.measure_biUnion_finset
        (fun σ₁ _ σ₂ _ hne => (disjoint_orderCone hne).preimage X)
        (fun σ _ => hX_meas (measurableSet_orderCone σ))]
    dsimp only [X]
    simp_rw [measure_orderCone_eq μ ν priorities hMeasurable hLaw hIndependent]
    -- Compare with `uniformPermutation (List.ofFn keys)` mapped by `BinarySearchTree.fromList`.
    rw [TimeM.uniformPermutation, PMF.map_comp, PMF.map_apply]
    have hlen : (List.ofFn keys).length = n := List.length_ofFn
    let eFin : Fin (List.ofFn keys).length ≃ Fin n := finCongr hlen
    have hdist :
        Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (List.ofFn keys).length)) =
          PMF.uniformFintype (Equiv.Perm (Fin (List.ofFn keys).length)) := by
      ext τ; simp
    rw [hdist, tsum_fintype]
    have hpmf_val : ∀ τ : Equiv.Perm (Fin (List.ofFn keys).length),
        PMF.uniformFintype (Equiv.Perm (Fin (List.ofFn keys).length)) τ =
          (Nat.factorial n : ℝ≥0∞)⁻¹ := fun τ => by
      simp [PMF.uniformFintype, Fintype.card_perm, Fintype.card_fin, hlen]
    simp_rw [hpmf_val]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ => Φ'.symm (Equiv.permCongr eFin τ)) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def, S,
        Equiv.apply_symm_apply] at hτ ⊢
      have hlist : (List.ofFn (Equiv.permCongr eFin τ)).map keys =
          List.ofFn (fun p => (List.ofFn keys).get (τ p)) := by
        rw [List.map_ofFn]
        refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
        simp only [List.getElem_ofFn, Function.comp_def, Equiv.permCongr_apply,
          eFin, finCongr_symm, finCongr_apply, List.get_eq_getElem]
        congr 1
      dsimp only [bstOfPerm]
      rw [hlist]
      exact hτ.symm
    · intro τ₁ _ τ₂ _ h
      exact (Equiv.permCongr eFin).injective (Φ'.symm.injective h)
    · intro σ hσ
      refine ⟨(Equiv.permCongr eFin).symm (Φ' σ), ?_,
        by rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def, S] at hσ ⊢
      have hlist :
          List.ofFn (fun p => (List.ofFn keys).get ((Equiv.permCongr eFin).symm (Φ' σ) p)) =
          (List.ofFn (Φ' σ)).map keys := by
        rw [List.map_ofFn]
        refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
        simp only [List.getElem_ofFn, Function.comp_def, Equiv.permCongr_symm,
          Equiv.permCongr_apply, eFin, finCongr_symm, finCongr_apply, List.get_eq_getElem]
        congr 1
      rw [hlist]
      exact hσ.symm
    · intro _ _; rfl
  refine ⟨hlaw, fun k => ?_⟩
  have hexp := expectedTime_edgeDepth_uniformPermutation hn keys hkeys k
  refine ⟨?_, hexp⟩
  -- Compute `∫⁻ ω, edgeDepth (keys k) (Tree.keyTree (trees ω)) ∂μ` via `orderCone σ`.
  have hfun_ae : (fun ω => (edgeDepth (keys k) (Tree.keyTree (trees ω)) : ℝ≥0∞)) =ᵐ[μ]
      fun ω => ∑ σ : Equiv.Perm (Fin n),
        (X ⁻¹' orderCone σ).indicator
          (fun _ => (edgeDepth (keys k) (bstOfPerm (Φ' σ)) : ℝ≥0∞)) ω := by
    filter_upwards [hkeyTree_on_cone, hae_inj] with ω hkt hinj
    obtain ⟨σ₀, hσ₀⟩ := exists_orderCone_of_injective hinj
    rw [Finset.sum_eq_single σ₀]
    · rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' orderCone σ₀ from hσ₀), hkt σ₀ hσ₀]
    · intro σ _ hne
      rw [Set.indicator_of_notMem]
      intro hσ
      exact Set.disjoint_left.mp (disjoint_orderCone hne) hσ hσ₀
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hlint_sum : ∀ (T : Finset (Equiv.Perm (Fin n))),
      (∫⁻ ω, ∑ σ ∈ T, (X ⁻¹' orderCone σ).indicator
        (fun _ => (edgeDepth (keys k) (bstOfPerm (Φ' σ)) : ℝ≥0∞)) ω ∂μ) =
      ∑ σ ∈ T, ∫⁻ ω, (X ⁻¹' orderCone σ).indicator
        (fun _ => (edgeDepth (keys k) (bstOfPerm (Φ' σ)) : ℝ≥0∞)) ω ∂μ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.lintegral_add_left
        ((measurable_const).indicator (hX_meas (measurableSet_orderCone a))), ih]
  rw [MeasureTheory.lintegral_congr_ae hfun_ae, hlint_sum]
  simp_rw [MeasureTheory.lintegral_indicator (hX_meas (measurableSet_orderCone _)),
    MeasureTheory.setLIntegral_const]
  dsimp only [X]
  simp_rw [measure_orderCone_eq μ ν priorities hMeasurable hLaw hIndependent,
    ← Finset.sum_mul, mul_comm _ ((Nat.factorial n : ℝ≥0∞)⁻¹)]
  rw [← hexp, TimeM.expectedTime_uniformPermutation]
  have hlen : (List.ofFn keys).length = n := List.length_ofFn
  let eFin : Fin (List.ofFn keys).length ≃ Fin n := finCongr hlen
  congr 1
  · rw [hlen]
  · refine Fintype.sum_equiv (Φ'.trans (Equiv.permCongr eFin).symm) _ _ fun σ => ?_
    congr 3
    dsimp only [bstOfPerm]
    congr 1
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, Function.comp_def, Equiv.trans_apply, Equiv.permCongr_symm,
      Equiv.permCongr_apply, eFin, finCongr_symm, finCongr_apply, List.get_eq_getElem]
    congr 1

end Cslib.Algorithms.Lean.Treap
