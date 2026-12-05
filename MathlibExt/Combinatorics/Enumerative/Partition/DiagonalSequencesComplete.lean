/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec
public import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCount
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCountConsecutive
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases

/-!
# Diagonal sequences of integer partitions (complete)

Proves the remaining four statements from Michael Neubauer and Harmony Vargas, *Diagonal Sequences
of Integer Partitions*, INTEGERS 25 (2025), Article A60 (arXiv:2412.06856):

* `exists_unique_diagonalNormalForm` (Corollary 1): existence and uniqueness of the diagonal
  normal form for every partition of `n > 0`.
* `card_diagonalClass_filter_card_parts_eq_of_lt` (Proposition 9): number of partitions in a
  diagonal class with `k > q` parts.
* `card_diagonalClassOf_truncate` (Proposition 6): invariance of the diagonal class size when
  truncating an initial staircase above a multiplicity `s k ≥ 2` with vanishing intermediate
  multiplicities.
* `diagonalClass_classification_card_le_three` (Corollary 7 (1)–(3)): classification of diagonal
  classes of size `1`, `2`, and `3` for partitions of `n > 0`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Finset

/-! ### Part 1: Normal form existence and uniqueness -/

private def diagBlocks (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j => List.replicate (s (j + 1)) (j + 1)

private theorem diagBlocks_zero (s : ℕ → ℕ) : diagBlocks 0 s = [] := rfl

private theorem diagBlocks_succ (q : ℕ) (s : ℕ → ℕ) :
    diagBlocks (q + 1) s = List.replicate (s (q + 1)) (q + 1) ++ diagBlocks q s := by
  simp [diagBlocks, List.range_succ, List.reverse_append]

private theorem length_diagBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagBlocks q s).length = ∑ j ∈ Icc 1 q, s j := by
  induction q with
  | zero => simp [diagBlocks_zero]
  | succ q ih =>
    rw [diagBlocks_succ, List.length_append, List.length_replicate, ih,
      sum_Icc_succ_top (by omega : 1 ≤ q + 1), add_comm]

private theorem sum_diagBlocks (q : ℕ) (s : ℕ → ℕ) :
    (diagBlocks q s).sum = ∑ j ∈ Icc 1 q, j * s j := by
  induction q with
  | zero => simp [diagBlocks_zero]
  | succ q ih =>
    rw [diagBlocks_succ, List.sum_append, List.sum_const_nat, ih,
      sum_Icc_succ_top (by omega : 1 ≤ q + 1), mul_comm (s (q + 1)), add_comm]

private theorem diagBlocks_antitone (q : ℕ) (s : ℕ → ℕ) :
    (diagBlocks q s).Pairwise (· ≥ ·) := by
  induction q with
  | zero => simp [diagBlocks_zero]
  | succ q ih =>
    rw [diagBlocks_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih, fun a ha b hb => ?_⟩
    rw [List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩
    simp only [diagBlocks, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_replicate] at hb
    rcases hb with ⟨j, hj, _, rfl⟩
    omega

private theorem mem_diagBlocks_bounds {q : ℕ} {s : ℕ → ℕ} {x : ℕ} (hx : x ∈ diagBlocks q s) :
    1 ≤ x ∧ x ≤ q := by
  simp only [diagBlocks, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_replicate] at hx
  rcases hx with ⟨j, hj, _, rfl⟩
  omega

private theorem count_diagBlocks (q : ℕ) (s : ℕ → ℕ) (k : ℕ) :
    (diagBlocks q s).count k = if 1 ≤ k ∧ k ≤ q then s k else 0 := by
  induction q with
  | zero => simp [diagBlocks_zero]; omega
  | succ q ih =>
    rw [diagBlocks_succ, List.count_append, List.count_replicate, ih]
    by_cases hk : k = q + 1
    · subst hk; simp
    · simp only [beq_iff_eq, eq_comm (a := q + 1), hk, ↓reduceIte, zero_add]
      have : (1 ≤ k ∧ k ≤ q) ↔ (1 ≤ k ∧ k ≤ q + 1) := by omega
      simp [this]

private theorem diagonalOfList_normalForm_stair (q : ℕ) (s : ℕ → ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ q) :
    diagonalOfList (diagonalNormalForm q s) j = j := by
  rw [diagonalOfList, diagonalNormalForm]
  cases j with
  | zero => omega
  | succ j' =>
    rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range'_1]
    omega

private theorem diagonalOfList_normalForm_gt (q : ℕ) (s : ℕ → ℕ) (i : ℕ) :
    diagonalOfList (diagonalNormalForm q s) (q + 1 + i) = (diagBlocks q s).getD i 0 := by
  rw [diagonalOfList, diagonalNormalForm]
  change (0 :: (List.range' 1 q ++ diagBlocks q s)).getD (q + 1 + i) 0 = _
  rw [show 0 :: (List.range' 1 q ++ diagBlocks q s) =
      (0 :: List.range' 1 q) ++ diagBlocks q s from rfl]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem diagonalOfList_normalForm_le_q (q : ℕ) (s : ℕ → ℕ) (k : ℕ) :
    diagonalOfList (diagonalNormalForm q s) k ≤ q := by
  cases k with
  | zero => simp [diagonalOfList]
  | succ k' =>
    by_cases hk : k' < q
    · rw [diagonalOfList_normalForm_stair q s (by omega) (by omega)]; omega
    · rw [show k' + 1 = q + 1 + (k' - q) by omega, diagonalOfList_normalForm_gt]
      by_cases hi : k' - q < (diagBlocks q s).length
      · rw [List.getD_eq_getElem _ _ hi]
        exact (mem_diagBlocks_bounds (List.getElem_mem hi)).2
      · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; omega

private theorem diagonalSequence_zero (s : Multiset ℕ) : diagonalSequence s 0 = 0 := by
  simp [diagonalSequence]

private theorem diagonalSequence_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) {k : ℕ}
    (hk : n < k) : diagonalSequence p.parts k = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [diagonalSequence_succ_eq_card, card_eq_zero, filter_eq_empty_iff]
    intro c hc hmem
    have hsum : c.1 + c.2 = k' := Finset.mem_antidiagonal.mp hc
    have hlt_row : c.2 < (YoungDiagram.ofPartition p).rowLen c.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hlt_col : c.1 < (YoungDiagram.ofPartition p).colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp
        ((YoungDiagram.ofPartition p).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hmem)
    have h1 : c.1 + 1 ≤ (YoungDiagram.ofPartition p).colLen 0 := hlt_col
    have h2 : c.2 < (YoungDiagram.ofPartition p).rowLen 0 :=
      lt_of_lt_of_le hlt_row ((YoungDiagram.ofPartition p).rowLen_anti 0 c.1 (Nat.zero_le _))
    have hcard : c.1 + c.2 + 1 ≤ (YoungDiagram.ofPartition p).card := by
      let S1 : Finset (ℕ × ℕ) := (range (c.1 + 1)).map
        ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩
      let S2 : Finset (ℕ × ℕ) := (Icc 1 c.2).map
        ⟨fun j => (0, j), fun _ _ h => congrArg Prod.snd h⟩
      have hdisj : Disjoint S1 S2 := by
        rw [disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx1
        obtain ⟨j, hj, heq⟩ := mem_map.mp hx2
        have h2 : j = 0 := congrArg Prod.snd heq
        have := (mem_Icc.mp hj).1; omega
      have hsub : S1 ∪ S2 ⊆ (YoungDiagram.ofPartition p).cells := by
        refine union_subset ?_ ?_
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
          have hi' := mem_range.mp hi
          exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
          have hj' := mem_Icc.mp hj
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_map, card_map, card_range, Nat.card_Icc] at hle
      change _ ≤ (YoungDiagram.ofPartition p).card at hle
      omega
    have hpn : (YoungDiagram.ofPartition p).card = n := YoungDiagram.card_ofPartition p
    omega

private theorem sum_diagonalSequence_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ Icc 1 n, diagonalSequence p.parts k = n := by
  have hrange : ∑ k ∈ range n, diagonalSequence p.parts (k + 1) =
      ∑ k ∈ Icc 1 n, diagonalSequence p.parts k := by
    rw [show Icc 1 n = (range n).map (addRightEmbedding 1) by
      ext x; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ => by omega⟩, sum_map]
    rfl
  rw [← hrange]
  simp_rw [diagonalSequence_succ_eq_card]
  have hbij : ((YoungDiagram.ofPartition p).cells).card =
      ∑ k ∈ range n,
        ((Finset.antidiagonal k).filter fun c => c ∈ YoungDiagram.ofPartition p).card := by
    rw [← card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, mem_biUnion, mem_range, mem_filter,
        Finset.mem_antidiagonal]
      constructor
      · intro hij
        have hlt : i + j < n := by
          by_contra hge
          have h0 := diagonalSequence_eq_zero_of_gt p (show n < i + j + 1 by omega)
          rw [diagonalSequence_succ_eq_card, card_eq_zero, filter_eq_empty_iff] at h0
          exact h0 (Finset.mem_antidiagonal.mpr rfl) hij
        exact ⟨i + j, hlt, rfl, hij⟩
      · rintro ⟨_, _, _, hij⟩; exact hij
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro c hc1 hc2
      have h1 := Finset.mem_antidiagonal.mp (mem_filter.mp hc1).1
      have h2 := Finset.mem_antidiagonal.mp (mem_filter.mp hc2).1
      exact hne (h1.symm.trans h2)
  rw [← hbij]
  exact YoungDiagram.card_ofPartition p

private theorem sum_diagonalNormalForm (q : ℕ) (s : ℕ → ℕ) :
    (diagonalNormalForm q s).sum = q * (q + 1) / 2 + ∑ k ∈ Icc 1 q, k * s k := by
  rw [diagonalNormalForm, List.sum_append]
  change (List.range' 1 q).sum + (diagBlocks q s).sum = _
  rw [sum_diagBlocks]
  congr 1
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range'_concat, List.sum_append, List.sum_singleton, ih]
    have h2 : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
    have h2' : 2 ∣ (q + 1) * (q + 2) := Nat.even_mul_succ_self (q + 1) |>.two_dvd
    have hmul : (q + 1) * (q + 2) = q * (q + 1) + 2 * (q + 1) := by ring
    rw [show q + 1 + 1 = q + 2 by omega]
    omega

/-- **Existence and uniqueness of the diagonal normal form.** Write $v^{(m)}$ for $m$ copies of
$v$. For every partition $\alpha$ of $n \ge 1$ there are an integer $q > 0$ and natural numbers
$s_1, \dots, s_q$ such that the diagonal sequence of $\alpha$, indexed from $0$, is
$(0, 1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)}, 0, 0, \dots)$ and
$q(q+1)/2 + \sum_{k=1}^{q} k s_k = n$. Moreover $q$ and $s_1, \dots, s_q$ are unique: if
$q' > 0$ and $s'_1, \dots, s'_{q'}$ give the same diagonal sequence, then $q' = q$ and
$s'_k = s_k$ for $1 \le k \le q$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 1. -/
public theorem exists_unique_diagonalNormalForm {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) :
    ∃ q, 0 < q ∧ ∃ s : ℕ → ℕ,
      diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s) ∧
      q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n ∧
      ∀ q' (s' : ℕ → ℕ), 0 < q' →
        diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q' s') →
        q' = q ∧ ∀ k ∈ Finset.Icc 1 q, s' k = s k := by
  set d := diagonalSequence p.parts with hd_def
  have hd1 : d 1 = 1 := by
    have hpos : 0 < d 1 := by
      rw [hd_def, show (1 : ℕ) = 0 + 1 from rfl, diagonalSequence_succ_eq_card, card_pos]
      refine ⟨(0, 0), mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr rfl, ?_⟩⟩
      have hcard : 0 < (YoungDiagram.ofPartition p).card := by
        rw [YoungDiagram.card_ofPartition]; exact hn
      obtain ⟨c, hc⟩ := card_pos.mp hcard
      exact (YoungDiagram.ofPartition p).isLowerSet
        (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩) hc
    have hle : d 1 ≤ 1 := by
      have := (diagonalSequence_succ_le_and_antitone p 0).1.1
      simpa [hd_def, diagonalSequence_zero] using this
    omega
  let S : Finset ℕ := (Icc 1 n).filter fun j => d j = j
  have hS : S.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, hd1⟩⟩
  let q := S.max' hS
  have hq_mem : q ∈ S := S.max'_mem hS
  have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq_mem).1).1
  have hqn : q ≤ n := (mem_Icc.mp (mem_filter.mp hq_mem).1).2
  have hdq : d q = q := (mem_filter.mp hq_mem).2
  have hstair : ∀ j ∈ Icc 1 q, d j = j := by
    have hstep := (diagonalSequence_succ_le_and_antitone p (q - 1)).1.2
    have hqeq : q - 1 + 1 = q := by omega
    rw [hqeq, ← hd_def] at hstep
    have hprev : d (q - 1) ≤ q - 1 := by
      have : ∀ m, d m ≤ m := by
        intro m
        induction m with
        | zero => simp [hd_def, diagonalSequence_zero]
        | succ m ih =>
          have := (diagonalSequence_succ_le_and_antitone p m).1.1
          rw [← hd_def] at this
          omega
      exact this (q - 1)
    have hinc := (diagonalSequence_succ_le_and_antitone p (q - 1)).1.1
    rw [hqeq, ← hd_def] at hinc
    exact hstep.mp (by omega)
  have hq_next : d (q + 1) ≤ d q := by
    have hinc := (diagonalSequence_succ_le_and_antitone p q).1.1
    rw [← hd_def] at hinc
    by_contra hgt
    have heq : d (q + 1) = q + 1 := by omega
    have hlt : q + 1 ≤ n := by
      by_contra hbig
      have h0 := diagonalSequence_eq_zero_of_gt p (by omega : n < q + 1)
      rw [← hd_def] at h0
      omega
    have hmem : q + 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlt⟩, heq⟩
    have := S.le_max' (q + 1) hmem
    omega
  have hanti : ∀ m, q ≤ m → d (m + 1) ≤ d m := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction t with
    | zero => simpa using hq_next
    | succ t ih =>
      have := (diagonalSequence_succ_le_and_antitone p (q + t)).2
      rw [← hd_def] at this
      exact this ih
  have hanti_le : ∀ a b, q ≤ a → a ≤ b → d b ≤ d a := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact le_trans (hanti (a + t) (by omega)) ih
  let s : ℕ → ℕ := fun k => ((Icc (q + 1) n).filter fun j => d j = k).card
  let tail : List ℕ := ((List.range' (q + 1) (n - q)).map d).filter (· ≠ 0)
  have htail_pair : tail.Pairwise (· ≥ ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [List.getElem_range'_1]
    exact hanti_le (q + 1 + i) (q + 1 + j) (by omega) (by omega)
  have htail_count : ∀ k, tail.count k = (diagBlocks q s).count k := by
    intro k
    rw [count_diagBlocks]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show ¬ (1 ≤ 0) by omega, false_and, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hmem
      exact (by simpa using (List.mem_filter.mp hmem).2 : (0 : ℕ) ≠ 0) rfl
    · by_cases hkq : k ≤ q
      · simp only [show 1 ≤ k by omega, hkq, and_self, ↓reduceIte]
        have hcnt_t : tail.count k = ((List.range' (q + 1) (n - q)).map d).count k := by
          simp only [tail, List.count_filter, ne_eq, hk0, not_false_eq_true, decide_true]
        rw [hcnt_t, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        have hnodup : (List.range' (q + 1) (n - q)).Nodup := List.nodup_range'
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hnodup)]
        congr 1
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Function.comp_apply,
          beq_iff_eq, mem_filter, mem_Icc]
        omega
      · simp only [hkq, and_false, ↓reduceIte]
        rw [List.count_eq_zero]
        intro hmem
        have hm := List.mem_filter.mp hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm.1
        rw [List.mem_range'_1] at hj
        have hle := hanti_le q j le_rfl (by omega)
        omega
  have htail_eq : tail = diagBlocks q s := by
    have hperm : tail.Perm (diagBlocks q s) := List.perm_iff_count.mpr htail_count
    have h1 : tail.SortedGE := htail_pair.sortedGE
    have h2 : (diagBlocks q s).SortedGE := (diagBlocks_antitone q s).sortedGE
    exact hperm.eq_of_sortedGE h1 h2
  have hd_eq : d = diagonalOfList (diagonalNormalForm q s) := by
    funext k
    cases k with
    | zero => simp [d, diagonalSequence_zero, diagonalOfList]
    | succ k' =>
      by_cases hk : k' + 1 ≤ q
      · rw [hstair (k' + 1) (mem_Icc.mpr ⟨by omega, hk⟩),
          diagonalOfList_normalForm_stair q s (by omega) hk]
      · set i := k' + 1 - (q + 1)
        have hkeq : k' + 1 = q + 1 + i := by omega
        rw [hkeq, diagonalOfList_normalForm_gt, ← htail_eq]
        have htail_prefix : ∀ r (hr : r < tail.length),
            tail[r] = d (q + 1 + r) := by
          have hsplit : ((List.range' (q + 1) (n - q)).map d) =
              tail ++ List.replicate (((List.range' (q + 1) (n - q)).map d).count 0) 0 := by
            have hanti_map : ((List.range' (q + 1) (n - q)).map d).Pairwise (· ≥ ·) := by
              rw [List.pairwise_map]
              refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
              simp only [List.getElem_range'_1]
              exact hanti_le (q + 1 + a) (q + 1 + b) (by omega) (by omega)
            have hperm_split : ((List.range' (q + 1) (n - q)).map d).Perm
                (tail ++ List.replicate (((List.range' (q + 1) (n - q)).map d).count 0) 0) := by
              rw [List.perm_iff_count]
              intro x
              rw [List.count_append, List.count_replicate]
              by_cases hx : x = 0
              · subst hx
                have h0 : tail.count 0 = 0 := by
                  rw [List.count_eq_zero]
                  intro hm
                  have := (List.mem_filter.mp hm).2
                  simp at this
                simp [h0]
              · simp [tail, List.count_filter, hx, beq_iff_eq, eq_comm (a := 0)]
            have hpair_rhs : (tail ++ List.replicate
                (((List.range' (q + 1) (n - q)).map d).count 0) 0).Pairwise (· ≥ ·) := by
              rw [List.pairwise_append]
              exact ⟨htail_pair, List.pairwise_replicate.mpr (Or.inr le_rfl),
                fun a _ b hb => by rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le a⟩
            exact hperm_split.eq_of_sortedGE hanti_map.sortedGE hpair_rhs.sortedGE
          intro r hr
          have hlt_all : r < ((List.range' (q + 1) (n - q)).map d).length := by
            rw [hsplit, List.length_append]; omega
          have hget : ((List.range' (q + 1) (n - q)).map d)[r] = tail[r] := by
            rw [← List.getD_eq_getElem _ 0 hlt_all, ← List.getD_eq_getElem _ 0 hr, hsplit,
              List.getD_append _ _ _ _ hr]
          rw [← hget, List.getElem_map, List.getElem_range'_1]
        by_cases hi : i < tail.length
        · rw [List.getD_eq_getElem _ _ hi, htail_prefix i hi]
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
          by_cases hin : q + 1 + i ≤ n
          · have hmem : d (q + 1 + i) = 0 := by
              by_contra hne
              have hpos : ∀ r ≤ i, d (q + 1 + r) ≠ 0 := by
                intro r hr h0
                have := hanti_le (q + 1 + r) (q + 1 + i) (by omega) (by omega)
                omega
              have hlen_ge : i + 1 ≤ tail.length := by
                have hsub : (List.range (i + 1)).map (fun r => d (q + 1 + r)) =
                    (((List.range' (q + 1) (n - q)).map d).take (i + 1)) := by
                  apply List.ext_getElem (by simp; omega)
                  intro r hr1 hr2
                  simp [List.getElem_take, List.getElem_map]
                have hfilt_take : (((List.range' (q + 1) (n - q)).map d).take (i + 1)).filter
                    (· ≠ 0) = ((List.range' (q + 1) (n - q)).map d).take (i + 1) := by
                  rw [← hsub, List.filter_eq_self]
                  intro x hx
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
                  simp [hpos r (by rw [List.mem_range] at hr; omega)]
                have hle : ((((List.range' (q + 1) (n - q)).map d).take (i + 1)).filter
                    (· ≠ 0)).length ≤ tail.length := by
                  have hsplit2 := List.take_append_drop (i + 1)
                    ((List.range' (q + 1) (n - q)).map d)
                  conv_rhs =>
                    rw [show tail = ((List.range' (q + 1) (n - q)).map d).filter (· ≠ 0) from rfl,
                      ← hsplit2, List.filter_append, List.length_append]
                  omega
                rw [hfilt_take, List.length_take] at hle
                simp at hle; omega
              omega
            exact hmem
          · exact diagonalSequence_eq_zero_of_gt p (by omega)
  have hsum_eq : q * (q + 1) / 2 + ∑ k ∈ Icc 1 q, k * s k = n := by
    rw [← sum_diagonalNormalForm, ← sum_diagonalSequence_eq p]
    have hL : (diagonalNormalForm q s).length ≤ n := by
      rw [diagonalNormalForm, List.length_append, List.length_range']
      change q + (diagBlocks q s).length ≤ n
      rw [← htail_eq]
      have hle : tail.length ≤ ((List.range' (q + 1) (n - q)).map d).length :=
        List.length_filter_le _ _
      simp at hle; omega
    have hsum_list : (diagonalNormalForm q s).sum =
        ∑ k ∈ Icc 1 n, diagonalOfList (diagonalNormalForm q s) k := by
      rw [show Icc 1 n = (range n).map (addRightEmbedding 1) by
        ext x; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
        exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ => by omega⟩, sum_map]
      simp only [addRightEmbedding_apply, diagonalOfList, List.getD_cons_succ]
      rw [← Finset.sum_range_add_sum_Ico _ hL]
      have hzero : ∑ k ∈ Ico (diagonalNormalForm q s).length n,
          (diagonalNormalForm q s).getD k 0 = 0 :=
        Finset.sum_eq_zero fun k hk => List.getD_eq_default _ _ (mem_Ico.mp hk).1
      rw [hzero, add_zero]
      have hsum_getD : ∀ l : List ℕ, l.sum = ∑ k ∈ range l.length, l.getD k 0 := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          simp [add_comm]
      exact hsum_getD (diagonalNormalForm q s)
    rw [hsum_list, ← hd_eq]
  refine ⟨q, hq1, s, hd_eq, hsum_eq, ?_⟩
  intro q' s' hq' hd'
  have heq : diagonalOfList (diagonalNormalForm q' s') =
      diagonalOfList (diagonalNormalForm q s) := hd'.symm.trans hd_eq
  have hqq' : q' = q := by
    have hle1 : q' ≤ q := by
      have h1 := diagonalOfList_normalForm_stair q' s' hq' le_rfl
      have h2 := diagonalOfList_normalForm_le_q q s q'
      have := congrFun heq q'
      omega
    have hle2 : q ≤ q' := by
      have h1 := diagonalOfList_normalForm_stair q s hq1 le_rfl
      have h2 := diagonalOfList_normalForm_le_q q' s' q
      have := congrFun heq q
      omega
    omega
  subst hqq'
  refine ⟨rfl, fun k hk => ?_⟩
  have hblocks_eq : diagBlocks q s' = diagBlocks q s := by
    have hget : ∀ i, (diagBlocks q s').getD i 0 = (diagBlocks q s).getD i 0 := fun i => by
      rw [← diagonalOfList_normalForm_gt, ← diagonalOfList_normalForm_gt, heq]
    have hpos_b : ∀ (f : ℕ → ℕ) x, x ∈ diagBlocks q f → x ≠ 0 := fun _ _ hx => by
      have := (mem_diagBlocks_bounds hx).1; omega
    have hlen : (diagBlocks q s').length = (diagBlocks q s).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := hget (diagBlocks q s').length
        rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at h1
        exact hpos_b s _ (List.getElem_mem hlt) h1.symm
      · have h1 := hget (diagBlocks q s).length
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_default _ _ le_rfl] at h1
        exact hpos_b s' _ (List.getElem_mem hlt) h1
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have h1 := hget i
    rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h1
  have hcnt := congrArg (List.count k) hblocks_eq
  rw [count_diagBlocks, count_diagBlocks] at hcnt
  have hk' := mem_Icc.mp hk
  simpa [hk'.1, hk'.2] using hcnt

/-! ### Part 2: Truncating an initial staircase above a repeated value -/

private theorem diagonalMinPartition_partition (q : ℕ) (_hq : 1 ≤ q) (s : ℕ → ℕ) :
    ∃ p : Nat.Partition (q * (q + 1) / 2 + ∑ j ∈ Icc 1 q, j * s j),
      diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s) := by
  have hpos : ∀ x ∈ diagonalMinPartition q s, 0 < x := by
    intro x hx
    unfold diagonalMinPartition at hx
    obtain ⟨j, _, hxj⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hxj).2]
    exact Nat.succ_pos _
  have hsum : (diagonalMinPartition q s).sum = q * (q + 1) / 2 + ∑ j ∈ Icc 1 q, j * s j := by
    have h1 : (diagonalMinPartition q s : Multiset ℕ) = (diagonalNormalForm q s : Multiset ℕ) :=
      (diagonalSequence_max_eq_min_and_multiset q s).2.2.symm
    have h2 : (diagonalMinPartition q s).sum = (diagonalNormalForm q s).sum := by
      simpa using congrArg Multiset.sum h1
    exact h2.trans (sum_diagonalNormalForm q s)
  refine ⟨⟨↑(diagonalMinPartition q s), fun hx => hpos _ (Multiset.mem_coe.mp hx),
    by simpa using hsum⟩, (diagonalSequence_max_eq_min_and_multiset q s).2.1⟩

/-- **Truncating the initial staircase.** Let $1 \le k < q$ and let $s = (s_1, s_2, \dots)$ be a
sequence of natural numbers with $s_k \ge 2$ and $s_j = 0$ for all $k < j \le q$. Then the
number of partitions whose diagonal sequence has normal form
$(1, 2, \dots, q, k^{(s_k)}, (k-1)^{(s_{k-1})}, \dots, 1^{(s_1)})$ equals the number of
partitions whose diagonal sequence has normal form
$(1, 2, \dots, k, k^{(s_k)}, (k-1)^{(s_{k-1})}, \dots, 1^{(s_1)})$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 6. -/
public theorem card_diagonalClassOf_truncate (q k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k)
    (hkq : k < q) (hsk : 2 ≤ s k) (hs : ∀ j ∈ Finset.Ioc k q, s j = 0) :
    (diagonalClassOf (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * s j)
        (diagonalOfList (diagonalNormalForm q s))).card =
      (diagonalClassOf (k * (k + 1) / 2 + ∑ j ∈ Finset.Icc 1 k, j * s j)
        (diagonalOfList (diagonalNormalForm k s))).card := by
  obtain ⟨pq, hpq⟩ := diagonalMinPartition_partition q (by omega) s
  obtain ⟨pk, hpk⟩ := diagonalMinPartition_partition k hk s
  have hclq : diagonalClassOf (q * (q + 1) / 2 + ∑ j ∈ Icc 1 q, j * s j)
      (diagonalOfList (diagonalNormalForm q s)) = diagonalClass pq := by
    rw [← hpq]; rfl
  have hclk : diagonalClassOf (k * (k + 1) / 2 + ∑ j ∈ Icc 1 k, j * s j)
      (diagonalOfList (diagonalNormalForm k s)) = diagonalClass pk := by
    rw [← hpk]; rfl
  rw [hclq, hclk]
  have hblocks_eq : diagBlocks q s = diagBlocks k s := by
    have haux : ∀ t, (∀ j ∈ Ioc k (k + t), s j = 0) → diagBlocks (k + t) s = diagBlocks k s := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro hst
        rw [show k + (t + 1) = (k + t) + 1 by omega, diagBlocks_succ,
          hst (k + t + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩), List.replicate_zero, List.nil_append]
        exact ih (fun j hj => hst j (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1, by
          have := (mem_Ioc.mp hj).2; omega⟩))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkq.le
    exact haux t hs
  let B := (diagBlocks k s).length
  have hB : 2 ≤ B := by
    have hcnt := count_diagBlocks k s k
    simp only [hk, le_rfl, and_self, ↓reduceIte] at hcnt
    have hle : (diagBlocks k s).count k ≤ (diagBlocks k s).length := List.count_le_length
    change 2 ≤ (diagBlocks k s).length
    omega
  have hLq_last : diagonalSequence pq.parts (q + B) ≠ 0 := by
    rw [hpq, show q + B = q + 1 + (B - 1) by omega, diagonalOfList_normalForm_gt, hblocks_eq,
      List.getD_eq_getElem _ _ (by omega)]
    have := (mem_diagBlocks_bounds
      (List.getElem_mem (show B - 1 < (diagBlocks k s).length by omega))).1
    omega
  have hLq_end : diagonalSequence pq.parts (q + B + 1) = 0 := by
    rw [hpq, show q + B + 1 = q + 1 + B by omega, diagonalOfList_normalForm_gt, hblocks_eq,
      List.getD_eq_default _ _ le_rfl]
  have hLk_last : diagonalSequence pk.parts (k + B) ≠ 0 := by
    rw [hpk, show k + B = k + 1 + (B - 1) by omega, diagonalOfList_normalForm_gt,
      List.getD_eq_getElem _ _ (by omega)]
    have := (mem_diagBlocks_bounds
      (List.getElem_mem (show B - 1 < (diagBlocks k s).length by omega))).1
    omega
  have hLk_end : diagonalSequence pk.parts (k + B + 1) = 0 := by
    rw [hpk, show k + B + 1 = k + 1 + B by omega, diagonalOfList_normalForm_gt,
      List.getD_eq_default _ _ le_rfl]
  have hq_stair : ∀ j ∈ Icc 1 q, diagonalSequence pq.parts j = j := fun j hj => by
    rw [hpq]; exact diagonalOfList_normalForm_stair q s (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hq_next : diagonalSequence pq.parts (q + 1) ≠ q + 1 := by
    rw [hpq]; have := diagonalOfList_normalForm_le_q q s (q + 1); omega
  have hk_stair : ∀ j ∈ Icc 1 k, diagonalSequence pk.parts j = j := fun j hj => by
    rw [hpk]; exact diagonalOfList_normalForm_stair k s (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hk_next : diagonalSequence pk.parts (k + 1) ≠ k + 1 := by
    rw [hpk]; have := diagonalOfList_normalForm_le_q k s (k + 1); omega
  rw [card_diagonalClass_eq_prod_choose pq q (q + B) hq_stair hq_next hLq_last hLq_end,
    card_diagonalClass_eq_prod_choose pk k (k + B) hk_stair hk_next hLk_last hLk_end]
  rw [← Finset.mul_prod_erase (Ico q (q + B)) _ (mem_Ico.mpr ⟨le_rfl, by omega⟩),
    ← Finset.mul_prod_erase (Ico k (k + B)) _ (mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  have hfirst_val : ∀ r, r < 2 → (diagBlocks k s).getD r 0 = k := by
    intro r hr
    cases k with
    | zero => omega
    | succ k' =>
      rw [diagBlocks_succ, List.getD_append _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  have hfq : ((diagonalSequence pq.parts q - diagonalSequence pq.parts (q + 1)) +
      (diagonalSequence pq.parts (q + 1) - diagonalSequence pq.parts (q + 2)) + 1).choose
      (diagonalSequence pq.parts q - diagonalSequence pq.parts (q + 1) + 1) = 1 := by
    have h1 : diagonalSequence pq.parts (q + 1) = k := by
      rw [hpq, show q + 1 = q + 1 + 0 by omega, diagonalOfList_normalForm_gt, hblocks_eq,
        hfirst_val 0 (by omega)]
    have h2 : diagonalSequence pq.parts (q + 2) = k := by
      rw [hpq, show q + 2 = q + 1 + 1 by omega, diagonalOfList_normalForm_gt, hblocks_eq,
        hfirst_val 1 (by omega)]
    rw [h1, h2, Nat.sub_self, add_zero, Nat.choose_self]
  have hfk : ((diagonalSequence pk.parts k - diagonalSequence pk.parts (k + 1)) +
      (diagonalSequence pk.parts (k + 1) - diagonalSequence pk.parts (k + 2)) + 1).choose
      (diagonalSequence pk.parts k - diagonalSequence pk.parts (k + 1) + 1) = 1 := by
    have h1 : diagonalSequence pk.parts (k + 1) = k := by
      rw [hpk, show k + 1 = k + 1 + 0 by omega, diagonalOfList_normalForm_gt,
        hfirst_val 0 (by omega)]
    have h2 : diagonalSequence pk.parts (k + 2) = k := by
      rw [hpk, show k + 2 = k + 1 + 1 by omega, diagonalOfList_normalForm_gt,
        hfirst_val 1 (by omega)]
    rw [h1, h2, Nat.sub_self, add_zero, Nat.choose_self]
  rw [hfq, hfk, one_mul, one_mul]
  have hdiff_q : (Ico q (q + B)).erase q = Ico (q + 1) (q + B) := by
    ext x; simp only [mem_erase, mem_Ico]; omega
  have hdiff_k : (Ico k (k + B)).erase k = Ico (k + 1) (k + B) := by
    ext x; simp only [mem_erase, mem_Ico]; omega
  rw [hdiff_q, hdiff_k]
  refine Finset.prod_bij (fun i _ => i - (q - k)) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ico] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Ico] at hi₁ hi₂; omega
  · intro j hj
    simp only [mem_Ico] at hj
    exact ⟨j + (q - k), mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    simp only [mem_Ico] at hi
    have hshift : ∀ t : ℕ, diagonalSequence pq.parts (i + t) =
        diagonalSequence pk.parts (i - (q - k) + t) := by
      intro t
      rw [hpq, hpk, show i + t = q + 1 + (i - q - 1 + t) by omega,
        show i - (q - k) + t = k + 1 + (i - q - 1 + t) by omega,
        diagonalOfList_normalForm_gt, diagonalOfList_normalForm_gt, hblocks_eq]
    have h0 := hshift 0
    have h1 := hshift 1
    have h2 := hshift 2
    simp only [add_zero] at h0
    rw [h0, h1, h2]

/-! ### Part 3: Classification of diagonal classes of size at most 3 -/

private theorem choose_add_succ_eq_one_iff (a b : ℕ) :
    (a + b + 1).choose (a + 1) = 1 ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    have hle : a + 2 ≤ (a + b + 1).choose (a + 1) := by
      have hmono := Nat.choose_le_choose (a + 1) (show a + 2 ≤ a + b + 1 by omega)
      have hval : (a + 2).choose (a + 1) = a + 2 := by
        rw [show a + 2 = (a + 1) + 1 by omega, Nat.choose_succ_self_right]
      omega
    omega
  · rintro rfl; simp

private theorem choose_add_succ_eq_two_iff (a b : ℕ) :
    (a + b + 1).choose (a + 1) = 2 ↔ a = 0 ∧ b = 1 := by
  constructor
  · intro h
    have hb : 1 ≤ b := by
      by_contra h0; push Not at h0
      have : b = 0 := by omega
      subst this; simp at h
    have hle : a + 2 ≤ (a + b + 1).choose (a + 1) := by
      have hmono := Nat.choose_le_choose (a + 1) (show a + 2 ≤ a + b + 1 by omega)
      have hval : (a + 2).choose (a + 1) = a + 2 := by
        rw [show a + 2 = (a + 1) + 1 by omega, Nat.choose_succ_self_right]
      omega
    have ha : a = 0 := by omega
    subst ha
    simp only [zero_add, Nat.choose_one_right] at h
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; decide

private theorem choose_add_succ_eq_three_iff (a b : ℕ) :
    (a + b + 1).choose (a + 1) = 3 ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by
  constructor
  · intro h
    have hb : 1 ≤ b := by
      by_contra h0; push Not at h0
      have : b = 0 := by omega
      subst this; simp at h
    have hle : a + 2 ≤ (a + b + 1).choose (a + 1) := by
      have hmono := Nat.choose_le_choose (a + 1) (show a + 2 ≤ a + b + 1 by omega)
      have hval : (a + 2).choose (a + 1) = a + 2 := by
        rw [show a + 2 = (a + 1) + 1 by omega, Nat.choose_succ_self_right]
      omega
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · simp only [zero_add, Nat.choose_one_right] at h
      exact Or.inl ⟨rfl, by omega⟩
    · have hb1 : b = 1 := by
        change (1 + b + 1).choose 2 = 3 at h
        by_contra hne
        have hge : 4 ≤ (1 + b + 1).choose 2 := by
          have := Nat.choose_le_choose 2 (show 4 ≤ 1 + b + 1 by omega)
          have h42 : Nat.choose 4 2 = 6 := by decide
          omega
        omega
      exact Or.inr ⟨rfl, hb1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem diagonalSequence_concrete {n : ℕ} (β : Nat.Partition n) (d : List ℕ)
    (hdlen : n ≤ d.length ∨ ∀ m, d.length < m → m ≤ n → diagonalSequence β.parts m = 0)
    (hcheck : ∀ m ≤ d.length, diagonalSequence β.parts m = diagonalOfList d m) :
    diagonalSequence β.parts = diagonalOfList d := by
  funext m
  by_cases hm : m ≤ d.length
  · exact hcheck m hm
  · have h0d : diagonalOfList d m = 0 := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [diagonalOfList, List.getD_cons_succ, List.getD_eq_default _ _ (by omega)]
    rw [h0d]
    by_cases hmn : m ≤ n
    · rcases hdlen with hle | h0
      · omega
      · exact h0 m (by omega) hmn
    · exact diagonalSequence_eq_zero_of_gt β (by omega)

private theorem partition_of_list {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) : ∃ β : Nat.Partition n, β.parts = ↑l :=
  ⟨⟨↑l, fun hx => hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩, rfl⟩

private theorem image_parts_eq_of_card {n : ℕ} (p : Nat.Partition n) (S : Finset (Multiset ℕ))
    (hcard : (diagonalClass p).card = S.card)
    (hsub : ∀ s ∈ S, ∃ β ∈ diagonalClass p, β.parts = s) :
    (diagonalClass p).image (·.parts) = S := by
  have hsub' : S ⊆ (diagonalClass p).image (·.parts) := by
    intro s hs
    obtain ⟨β, hβ, rfl⟩ := hsub s hs
    exact mem_image_of_mem _ hβ
  have hinj : ((diagonalClass p).image (·.parts)).card = (diagonalClass p).card :=
    card_image_of_injective _ (fun _ _ h => Nat.Partition.ext h)
  exact (eq_of_subset_of_card_le hsub' (by omega)).symm

private theorem diagonalSequence_staircase_append_ones (q k : ℕ) (hq : 1 ≤ q) :
    diagonalSequence (Multiset.ofList ((q + k) :: (List.range' 1 (q - 1)).reverse)) =
        diagonalOfList (List.range' 1 q ++ List.replicate k 1) ∧
      diagonalSequence (Multiset.ofList ((List.range' 1 q).reverse ++ List.replicate k 1)) =
        diagonalOfList (List.range' 1 q ++ List.replicate k 1) := by
  let s : ℕ → ℕ := fun j => if j = 1 then k else 0
  have hnf : diagonalNormalForm q s = List.range' 1 q ++ List.replicate k 1 := by
    rw [diagonalNormalForm]
    congr 1
    change diagBlocks q s = List.replicate k 1
    cases q with
    | zero => omega
    | succ q' =>
      clear hq
      induction q' with
      | zero => simp [diagBlocks_succ, diagBlocks_zero, s]
      | succ q' ih =>
        rw [diagBlocks_succ]
        simp only [s, show q' + 1 + 1 ≠ 1 by omega, ↓reduceIte, List.replicate_zero,
          List.nil_append]
        exact ih
  have hmax_eq : diagonalMaxPartition q s = (q + k) :: (List.range' 1 (q - 1)).reverse := by
    unfold diagonalMaxPartition
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      have hsum : ∑ m ∈ Icc 1 q, s m = k := by
        rw [Finset.sum_eq_single 1]
        · simp [s]
        · intro b _ hb; simp [s, hb]
        · intro h1; exact (h1 (mem_Icc.mpr ⟨le_rfl, hq⟩)).elim
      simp [hsum]
    | succ i' =>
      have hsum0 : ∑ m ∈ Icc (i' + 1 + 1) q, s m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have := (mem_Icc.mp hm).1
        simp [s, show m ≠ 1 by omega]
      rw [hsum0, add_zero, List.getElem_cons_succ, List.getElem_reverse, List.getElem_range'_1]
      simp only [List.length_range']
      omega
  have hmin_eq : diagonalMinPartition q s = (List.range' 1 q).reverse ++ List.replicate k 1 := by
    unfold diagonalMinPartition
    cases q with
    | zero => omega
    | succ q' =>
      clear hq hnf hmax_eq
      induction q' with
      | zero =>
        simp [s, List.replicate_succ, List.range'_succ]
      | succ q' ih =>
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, List.range'_concat, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons_append]
        have h0 : s (q' + 1 + 1) = 0 := by simp [s]
        rw [h0, zero_add, List.replicate_one, List.singleton_append, ih]
        congr 1; omega
  obtain ⟨h1, h2, _⟩ := diagonalSequence_max_eq_min_and_multiset q s
  rw [hmax_eq, hmin_eq] at h1
  rw [hmin_eq, hnf] at h2
  exact ⟨h1.trans h2, h2⟩

private theorem diagonalSequence_staircase_append_twos (q k : ℕ) (hq : 2 ≤ q) :
    diagonalSequence (Multiset.ofList ([q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse)) =
        diagonalOfList (List.range' 1 q ++ List.replicate k 2) ∧
      diagonalSequence
          (Multiset.ofList ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1])) =
        diagonalOfList (List.range' 1 q ++ List.replicate k 2) ∧
      diagonalSequence
          (Multiset.ofList
            ((q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1))) =
        diagonalOfList (List.range' 1 q ++ List.replicate k 2) := by
  let s : ℕ → ℕ := fun j => if j = 2 then k else 0
  have hnf : diagonalNormalForm q s = List.range' 1 q ++ List.replicate k 2 := by
    rw [diagonalNormalForm]
    congr 1
    change diagBlocks q s = List.replicate k 2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
    clear hq
    induction t with
    | zero =>
      simp [diagBlocks_succ, diagBlocks_zero, s]
    | succ t ih =>
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega, diagBlocks_succ]
      simp only [s, show 2 + t + 1 ≠ 2 by omega, ↓reduceIte, List.replicate_zero, List.nil_append]
      exact ih
  have hmax_eq : diagonalMaxPartition q s =
      [q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse := by
    unfold diagonalMaxPartition
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    rcases i with _ | _ | i'
    · have hsum : ∑ m ∈ Icc 1 q, s m = k := by
        rw [Finset.sum_eq_single 2]
        · simp [s]
        · intro b _ hb; simp [s, hb]
        · intro h2; exact (h2 (mem_Icc.mpr ⟨by omega, hq⟩)).elim
      simp [hsum]
    · have hsum : ∑ m ∈ Icc 2 q, s m = k := by
        rw [Finset.sum_eq_single 2]
        · simp [s]
        · intro b _ hb; simp [s, hb]
        · intro h2; exact (h2 (mem_Icc.mpr ⟨le_rfl, hq⟩)).elim
      simp [hsum]
    · have hsum0 : ∑ m ∈ Icc (i' + 1 + 1 + 1) q, s m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have := (mem_Icc.mp hm).1
        simp [s, show m ≠ 2 by omega]
      rw [hsum0, add_zero, List.getElem_append_right (by simp), List.getElem_reverse,
        List.getElem_range'_1]
      simp only [List.length_cons, List.length_nil, List.length_range']
      omega
  have hmin_eq : diagonalMinPartition q s =
      (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] := by
    unfold diagonalMinPartition
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
    clear hq hnf hmax_eq
    induction t with
    | zero =>
      simp [s, List.range_succ]
    | succ t ih =>
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.flatMap_cons]
      have h0 : s (2 + t + 1) = 0 := by simp [s]; omega
      rw [h0, zero_add, List.replicate_one, List.singleton_append, ih]
      simp only [show 2 + t + 1 - 2 = (2 + t - 2) + 1 by omega, List.range'_concat,
        List.reverse_append, List.reverse_singleton, List.cons_append]
      congr 1; omega
  obtain ⟨h1, h2, _⟩ := diagonalSequence_max_eq_min_and_multiset q s
  rw [hmax_eq, hmin_eq] at h1
  rw [hmin_eq, hnf] at h2
  refine ⟨h1.trans h2, h2, ?_⟩
  let l3 : List ℕ := (q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1)
  funext m
  cases m with
  | zero => simp [diagonalSequence_zero, diagonalOfList]
  | succ m' =>
    have hcountP : ∀ t : ℕ, (Multiset.ofList l3).countP (t ≤ ·) =
        if t = 0 then l3.length
        else if t = 1 then q + k
        else if t ≤ q - 1 then q - t + 1
        else if t ≤ q + k then 1
        else 0 := by
      intro t
      change (l3 : Multiset ℕ).countP (t ≤ ·) = _
      rw [Multiset.coe_countP]
      simp only [l3, List.countP_cons, List.countP_append, List.countP_reverse,
        List.countP_replicate]
      have hr : (List.range' 2 (q - 2)).countP (fun x => decide (t ≤ x)) =
          if t ≤ 2 then q - 2 else if t ≤ q - 1 then q - t else 0 := by
        have hlen_f : (List.range' 2 (q - 2)).countP (fun x => decide (t ≤ x)) =
            ((Ico 2 q).filter fun x => t ≤ x).card := by
          rw [List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range')]
          congr 1; ext x
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
            mem_filter, mem_Ico]
          omega
        rw [hlen_f]
        have hfilt : (Ico 2 q).filter (fun x => t ≤ x) = Ico (max 2 t) q := by
          ext x; simp only [mem_filter, mem_Ico, max_le_iff]; omega
        rw [hfilt, Nat.card_Ico]
        split_ifs <;> omega
      rw [hr]
      simp only [List.length_cons, List.length_append, List.length_reverse, List.length_range',
        List.length_replicate, decide_eq_true_eq]
      split_ifs <;> omega
    rw [diagonalSequence]
    have hlhs : ((Icc 1 (m' + 1)).filter fun i =>
        i ≤ (Multiset.ofList l3).countP (m' + 1 + 1 - i ≤ ·)).card =
        if m' + 1 ≤ q then m' + 1
        else if m' + 1 ≤ q + k then 2
        else 0 := by
      have hset : (Icc 1 (m' + 1)).filter (fun i =>
          i ≤ (Multiset.ofList l3).countP (m' + 1 + 1 - i ≤ ·)) =
          if m' + 1 ≤ q then Icc 1 (m' + 1)
          else if m' + 1 ≤ q + k then {1, m' + 1}
          else ∅ := by
        ext i
        simp only [mem_filter, mem_Icc]
        by_cases h1 : m' + 1 ≤ q
        · simp only [h1, ↓reduceIte, mem_Icc, and_iff_left_iff_imp]
          rintro ⟨hi1, hi2⟩
          rw [hcountP]
          split_ifs <;> omega
        · by_cases h2 : m' + 1 ≤ q + k
          · simp only [h1, h2, ↓reduceIte, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨hi1, hi2⟩, hle⟩
              rw [hcountP] at hle
              split_ifs at hle <;> omega
            · rintro (rfl | rfl)
              · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
                rw [hcountP]; split_ifs <;> omega
              · refine ⟨⟨by omega, le_rfl⟩, ?_⟩
                rw [hcountP]; split_ifs <;> omega
          · simp only [h1, h2, ↓reduceIte, notMem_empty, iff_false, not_and]
            rintro ⟨hi1, hi2⟩ hle
            rw [hcountP] at hle
            split_ifs at hle <;> omega
      rw [hset]
      split_ifs with h1 h2
      · simp
      · rw [card_pair (by omega)]
      · simp
    rw [hlhs, diagonalOfList, List.getD_cons_succ]
    split_ifs with h1 h2
    · rw [List.getD_append _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range'_1]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- **Classification of diagonal classes of size at most three.** Let $n \ge 1$ and let $p$ be a
partition of $n$.
1. $|[\delta(p)]| = 1$ implies $n = \binom{q+1}{2}$ for some $q \ge 1$, $\delta(p) = (1, \dots, q)$,
   and $[\delta(p)]$ consists of the single partition $(q, q-1, \dots, 1)$.
2. $|[\delta(p)]| = 2$ implies either $n = \binom{q+1}{2} + k$ with $q \ge 1$, $k \ge 2$,
   $\delta(p) = (1, \dots, q, 1^{(k)})$ and $[\delta(p)] = \{(q+k, q-1, \dots, 1),\,
   (q, \dots, 1, 1^{(k)})\}$, or $n = 2$, $\delta(p) = (1, 1)$ and $[\delta(p)] = \{(2), (1, 1)\}$.
3. $|[\delta(p)]| = 3$ implies one of: $n = \binom{q+1}{2} + 2k$ with $q \ge 2$, $k \ge 2$,
   $\delta(p) = (1, \dots, q, 2^{(k)})$ and $[\delta(p)] = \{(q+k, q-1+k, q-2, \dots, 1),\,
   (q, \dots, 3, 2^{(k+1)}, 1),\, (q+k, q-1, \dots, 2, 1^{(k+1)})\}$; or
   $\delta(p) = (1, 2, 1)$ with $[\delta(p)] = \{(3, 1), (2, 2), (2, 1, 1)\}$; or
   $\delta(p) = (1, 2, 2)$ with $[\delta(p)] = \{(3, 2), (3, 1, 1), (2, 2, 1)\}$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 7 (1)–(3). -/
public theorem diagonalClass_classification_card_le_three {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) :
    ((diagonalClass p).card = 1 →
      ∃ q, 1 ≤ q ∧ n = (q + 1).choose 2 ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q) ∧
        (diagonalClass p).image (·.parts) = {(((List.range' 1 q).reverse : List ℕ) : Multiset ℕ)}) ∧
    ((diagonalClass p).card = 2 →
      (∃ q k, 1 ≤ q ∧ 2 ≤ k ∧ n = (q + 1).choose 2 + k ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 1) ∧
        (diagonalClass p).image (·.parts) =
          {(((q + k) :: (List.range' 1 (q - 1)).reverse : List ℕ) : Multiset ℕ),
            (((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) : Multiset ℕ)}) ∨
      (n = 2 ∧ diagonalSequence p.parts = diagonalOfList [1, 1] ∧
        (diagonalClass p).image (·.parts) = {{2}, {1, 1}})) ∧
    ((diagonalClass p).card = 3 →
      (∃ q k, 2 ≤ q ∧ 2 ≤ k ∧ n = (q + 1).choose 2 + 2 * k ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 2) ∧
        (diagonalClass p).image (·.parts) =
          {(([q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse : List ℕ) : Multiset ℕ),
            (((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] : List ℕ) :
              Multiset ℕ),
            (((q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1) :
              List ℕ) : Multiset ℕ)}) ∨
      (diagonalSequence p.parts = diagonalOfList [1, 2, 1] ∧
        (diagonalClass p).image (·.parts) = {{3, 1}, {2, 2}, {2, 1, 1}}) ∨
      (diagonalSequence p.parts = diagonalOfList [1, 2, 2] ∧
        (diagonalClass p).image (·.parts) = {{3, 2}, {3, 1, 1}, {2, 2, 1}})) := by
  obtain ⟨q, hq, s, hd, hsum, _⟩ := exists_unique_diagonalNormalForm hn p
  let d := diagonalSequence p.parts
  let B := (diagBlocks q s).length
  let L := q + B
  let b (i : ℕ) := d i - d (i + 1)
  let fac (i : ℕ) := (b i + b (i + 1) + 1).choose (b i + 1)
  have hstair : ∀ j ∈ Icc 1 q, d j = j := fun j hj => by
    rw [show d j = diagonalSequence p.parts j from rfl, hd]
    exact diagonalOfList_normalForm_stair q s (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hq_next : d (q + 1) ≠ q + 1 := by
    rw [show d (q + 1) = diagonalSequence p.parts (q + 1) from rfl, hd]
    have := diagonalOfList_normalForm_le_q q s (q + 1); omega
  have hL_last : d L ≠ 0 := by
    by_cases hB : B = 0
    · have : L = q := by omega
      rw [this, hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)]; omega
    · rw [show d L = diagonalSequence p.parts L from rfl, hd,
        show L = q + 1 + (B - 1) by omega, diagonalOfList_normalForm_gt,
        List.getD_eq_getElem _ _ (by omega)]
      have := (mem_diagBlocks_bounds
        (List.getElem_mem (show B - 1 < (diagBlocks q s).length by omega))).1
      omega
  have hL_end : d (L + 1) = 0 := by
    rw [show d (L + 1) = diagonalSequence p.parts (L + 1) from rfl, hd,
      show L + 1 = q + 1 + B by omega, diagonalOfList_normalForm_gt,
      List.getD_eq_default _ _ le_rfl]
  have hprod : (diagonalClass p).card = ∏ i ∈ Ico q L, fac i :=
    card_diagonalClass_eq_prod_choose p q L hstair hq_next hL_last hL_end
  have hfac_pos : ∀ i, 1 ≤ fac i := fun i =>
    Nat.choose_pos (by omega)
  have htri : q * (q + 1) / 2 = (q + 1).choose 2 := by
    rw [Nat.choose_two_right]; simp [mul_comm]
  have htail_anti : ∀ i j, q ≤ i → i ≤ j → d j ≤ d i := by
    intro i j hi hij
    have hstep : ∀ m, q ≤ m → d (m + 1) ≤ d m := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hmq
      · have := diagonalOfList_normalForm_le_q q s (q + 1)
        rw [hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)]
        simpa [d, hd] using this
      · have hm1 : d (m + 1) = (diagBlocks q s).getD (m - q) 0 := by
          rw [show d (m + 1) = diagonalSequence p.parts (m + 1) from rfl, hd,
            show m + 1 = q + 1 + (m - q) by omega, diagonalOfList_normalForm_gt]
        have hm0 : d m = (diagBlocks q s).getD (m - q - 1) 0 := by
          have hm_eq : m = q + 1 + (m - q - 1) := by omega
          rw [show d m = diagonalSequence p.parts (q + 1 + (m - q - 1)) by rw [← hm_eq], hd,
            diagonalOfList_normalForm_gt]
        rw [hm1, hm0]
        by_cases hlt : m - q < (diagBlocks q s).length
        · rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by omega)]
          exact List.pairwise_iff_getElem.mp (diagBlocks_antitone q s) (m - q - 1) (m - q)
            (by omega) hlt (by omega)
        · rw [List.getD_eq_default _ _ (not_lt.mp hlt)]; exact Nat.zero_le _
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact le_trans (hstep (i + t) (by omega)) ih
  have hfac_last_ge : q < L → 2 ≤ fac (L - 1) := by
    intro hqL
    have hbL : b L ≠ 0 := by
      change d L - d (L + 1) ≠ 0
      rw [hL_end, Nat.sub_zero]; exact hL_last
    have hne1 : fac (L - 1) ≠ 1 := by
      intro h1
      have : b (L - 1 + 1) = 0 := (choose_add_succ_eq_one_iff _ _).mp h1
      rw [show L - 1 + 1 = L by omega] at this
      exact hbL this
    have hpos := hfac_pos (L - 1)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: card = 1
    intro hcard1
    have hqL : L = q := by
      by_contra hne
      have hlt : q < L := by omega
      have hdiv : fac (L - 1) ∣ ∏ i ∈ Ico q L, fac i :=
        Finset.dvd_prod_of_mem fac (mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [← hprod, hcard1] at hdiv
      have := Nat.le_of_dvd Nat.one_pos hdiv
      have := hfac_last_ge hlt
      omega
    have hB0 : B = 0 := by omega
    have hblocks0 : diagBlocks q s = [] := List.eq_nil_of_length_eq_zero hB0
    have hsum_s : ∑ k ∈ Icc 1 q, k * s k = 0 := by
      rw [← sum_diagBlocks, hblocks0]; rfl
    have hnf : diagonalNormalForm q s = List.range' 1 q := by
      rw [diagonalNormalForm]
      change List.range' 1 q ++ diagBlocks q s = _
      rw [hblocks0, List.append_nil]
    refine ⟨q, hq, by omega, by rw [hd, hnf], ?_⟩
    apply image_parts_eq_of_card p _ (by simp [hcard1])
    intro x hx
    rw [mem_singleton.mp hx]
    have hpos : ∀ a ∈ (List.range' 1 q).reverse, 0 < a := by
      intro a ha; simp only [List.mem_reverse, List.mem_range'_1] at ha; omega
    have hsum_rev : (List.range' 1 q).reverse.sum = n := by
      rw [List.sum_reverse]
      have := sum_diagonalNormalForm q s
      rw [hnf, hsum_s, add_zero] at this
      omega
    obtain ⟨β, hβ⟩ := partition_of_list (List.range' 1 q).reverse hpos hsum_rev
    refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
    have h0 := (diagonalSequence_staircase_append_ones q 0 hq).2
    simpa [List.append_nil, hβ, hd, hnf] using h0
  · -- Case 2: card = 2
    intro hcard2
    have hqL : q < L := by
      by_contra hle
      have : Ico q L = ∅ := Ico_eq_empty (by omega)
      rw [this, prod_empty] at hprod; omega
    have hsplit : ∏ i ∈ Ico q L, fac i = (∏ i ∈ Ico q (L - 1), fac i) * fac (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      exact prod_Ico_succ_top (by omega) fac
    rw [hsplit] at hprod
    have hlast_ge := hfac_last_ge hqL
    have hpre_pos : 1 ≤ ∏ i ∈ Ico q (L - 1), fac i :=
      Finset.one_le_prod fun i _ => hfac_pos i
    have hlast_eq : fac (L - 1) = 2 := by nlinarith
    have hpre_eq : ∏ i ∈ Ico q (L - 1), fac i = 1 := by nlinarith
    have hlast_ab := (choose_add_succ_eq_two_iff (b (L - 1)) (b (L - 1 + 1))).mp hlast_eq
    rw [show L - 1 + 1 = L by omega] at hlast_ab
    have hdL : d L = 1 := by
      have : d L - d (L + 1) = 1 := hlast_ab.2
      rw [hL_end, Nat.sub_zero] at this; exact this
    have hbi0 : ∀ i ∈ Ico q (L - 1), b (i + 1) = 0 := by
      intro i hi
      have hdiv : fac i ∣ ∏ j ∈ Ico q (L - 1), fac j := Finset.dvd_prod_of_mem fac hi
      rw [hpre_eq] at hdiv
      have hf1 : fac i = 1 := Nat.eq_one_of_dvd_one hdiv
      exact (choose_add_succ_eq_one_iff _ _).mp hf1
    have hconst : ∀ j, q + 1 ≤ j → j ≤ L → d j = 1 := by
      intro j hj1 hj2
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj2
      induction t generalizing j with
      | zero => rw [show j = L by omega]; exact hdL
      | succ t ih =>
        have hnext : d (j + 1) = 1 := ih (j + 1) (by omega) (by omega) (by omega)
        have hbj : b j = 0 := by
          by_cases hjl : j = L - 1
          · subst hjl; exact hlast_ab.1
          · have := hbi0 (j - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
            rwa [show j - 1 + 1 = j by omega] at this
        have hanti_j := htail_anti j (j + 1) (by omega) (by omega)
        change d j - d (j + 1) = 0 at hbj
        omega
    have hblocks_ones : diagBlocks q s = List.replicate B 1 := by
      apply List.ext_getElem (by simp [B])
      intro i hi1 hi2
      rw [List.getElem_replicate]
      have h1 := hconst (q + 1 + i) (by omega) (by omega)
      rw [show d (q + 1 + i) = diagonalSequence p.parts (q + 1 + i) from rfl, hd,
        diagonalOfList_normalForm_gt, List.getD_eq_getElem _ _ hi1] at h1
      exact h1
    have hnf : diagonalNormalForm q s = List.range' 1 q ++ List.replicate B 1 := by
      rw [diagonalNormalForm]; change List.range' 1 q ++ diagBlocks q s = _; rw [hblocks_ones]
    have hsum_s : ∑ j ∈ Icc 1 q, j * s j = B := by
      rw [← sum_diagBlocks, hblocks_ones, List.sum_const_nat]; ring
    by_cases hB2 : 2 ≤ B
    · left
      refine ⟨q, B, hq, hB2, by omega, by rw [hd, hnf], ?_⟩
      let l1 : List ℕ := (q + B) :: (List.range' 1 (q - 1)).reverse
      let l2 : List ℕ := (List.range' 1 q).reverse ++ List.replicate B 1
      have hne : (↑l1 : Multiset ℕ) ≠ ↑l2 := by
        intro heq
        have hcard_eq := congrArg Multiset.card heq
        simp only [l1, l2, Multiset.coe_card, List.length_cons, List.length_append,
          List.length_reverse, List.length_range', List.length_replicate] at hcard_eq
        omega
      apply image_parts_eq_of_card p _ (by rw [hcard2, card_pair hne])
      intro x hx
      have hseq := diagonalSequence_staircase_append_ones q B hq
      rcases mem_insert.mp hx with rfl | hx'
      · have hpos : ∀ a ∈ l1, 0 < a := by
          intro a ha
          simp only [l1, List.mem_cons, List.mem_reverse, List.mem_range'_1] at ha
          rcases ha with rfl | ⟨_, _⟩ <;> omega
        have hsum1 : l1.sum = n := by
          simp only [l1, List.sum_cons, List.sum_reverse]
          have htri' : (List.range' 1 (q - 1)).sum = (q - 1) * q / 2 := by
            have h0 : diagBlocks (q - 1) (fun _ => 0) = [] := by
              have hlen : (diagBlocks (q - 1) (fun _ => 0)).length = 0 := by
                rw [length_diagBlocks]; simp
              exact List.eq_nil_of_length_eq_zero hlen
            have := sum_diagonalNormalForm (q - 1) (fun _ => 0)
            rw [diagonalNormalForm] at this
            change (List.range' 1 (q - 1) ++ diagBlocks (q - 1) (fun _ => 0)).sum = _ at this
            rw [h0, List.append_nil] at this
            simp only [mul_zero, sum_const_zero, add_zero] at this
            rw [this, show q - 1 + 1 = q by omega]
          rw [htri']
          have h2q : 2 ∣ (q - 1) * q := by
            have := Nat.even_mul_succ_self (q - 1) |>.two_dvd
            rwa [show q - 1 + 1 = q by omega] at this
          have h2q' : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
          have hmul : q * (q + 1) = (q - 1) * q + 2 * q := by
            cases q with
            | zero => omega
            | succ q' => simp; ring
          omega
        obtain ⟨β, hβ⟩ := partition_of_list l1 hpos hsum1
        exact ⟨β, mem_diagonalClass_iff.mpr (by rw [hβ, hseq.1, hd, hnf]), hβ⟩
      · rw [mem_singleton.mp hx']
        have hpos : ∀ a ∈ l2, 0 < a := by
          intro a ha
          simp only [l2, List.mem_append, List.mem_reverse, List.mem_range'_1,
            List.mem_replicate] at ha
          rcases ha with ⟨_, _⟩ | ⟨_, rfl⟩ <;> omega
        have hsum2 : l2.sum = n := by
          simp only [l2, List.sum_append, List.sum_reverse, List.sum_const_nat]
          have := sum_diagonalNormalForm q s
          rw [hnf, List.sum_append, List.sum_const_nat] at this
          omega
        obtain ⟨β, hβ⟩ := partition_of_list l2 hpos hsum2
        exact ⟨β, mem_diagonalClass_iff.mpr (by rw [hβ, hseq.2, hd, hnf]), hβ⟩
    · right
      have hB1 : B = 1 := by omega
      have hLq1 : L - 1 = q := by omega
      have hbq : b q = 0 := hLq1 ▸ hlast_ab.1
      have hq1 : q = 1 := by
        have h1 := hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)
        have h2 := hconst (q + 1) le_rfl (by omega)
        change d q - d (q + 1) = 0 at hbq
        omega
      have hn2 : n = 2 := by rw [← hsum, hsum_s, hq1, hB1]
      subst hn2
      have hnf2 : diagonalNormalForm q s = [1, 1] := by rw [hnf, hq1, hB1]; decide
      refine ⟨rfl, by rw [hd, hnf2], ?_⟩
      apply image_parts_eq_of_card p _ (by rw [hcard2]; decide)
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · obtain ⟨β, hβ⟩ := partition_of_list (n := 2) [2] (by simp) (by decide)
        refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
        rw [hd, hnf2]
        exact diagonalSequence_concrete β [1, 1] (Or.inl (by decide)) (fun m hm => by
          rw [hβ]; simp only [List.length_cons, List.length_nil] at hm; interval_cases m <;> decide)
      · rw [mem_singleton.mp hx']
        obtain ⟨β, hβ⟩ := partition_of_list (n := 2) [1, 1] (by simp) (by decide)
        refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
        rw [hd, hnf2]
        exact diagonalSequence_concrete β [1, 1] (Or.inl (by decide)) (fun m hm => by
          rw [hβ]; simp only [List.length_cons, List.length_nil] at hm; interval_cases m <;> decide)
  · -- Case 3: card = 3
    intro hcard3
    have hqL : q < L := by
      by_contra hle
      have : Ico q L = ∅ := Ico_eq_empty (by omega)
      rw [this, prod_empty] at hprod; omega
    have hsplit : ∏ i ∈ Ico q L, fac i = (∏ i ∈ Ico q (L - 1), fac i) * fac (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      exact prod_Ico_succ_top (by omega) fac
    rw [hsplit] at hprod
    have hlast_ge := hfac_last_ge hqL
    have hpre_pos : 1 ≤ ∏ i ∈ Ico q (L - 1), fac i :=
      Finset.one_le_prod fun i _ => hfac_pos i
    have hlast_eq : fac (L - 1) = 3 := by
      have hdiv : fac (L - 1) ∣ 3 := ⟨∏ i ∈ Ico q (L - 1), fac i, by
        rw [mul_comm, ← hprod, hcard3]⟩
      have hle3 : fac (L - 1) ≤ 3 := Nat.le_of_dvd (by decide) hdiv
      have h23 : fac (L - 1) = 2 ∨ fac (L - 1) = 3 := by omega
      rcases h23 with h2 | h3
      · rw [h2] at hdiv; exact absurd hdiv (by decide)
      · exact h3
    have hpre_eq : ∏ i ∈ Ico q (L - 1), fac i = 1 := by
      rw [hlast_eq] at hprod; omega
    have hlast_ab := (choose_add_succ_eq_three_iff (b (L - 1)) (b (L - 1 + 1))).mp hlast_eq
    rw [show L - 1 + 1 = L by omega] at hlast_ab
    have hbi0 : ∀ i ∈ Ico q (L - 1), b (i + 1) = 0 := by
      intro i hi
      have hdiv : fac i ∣ ∏ j ∈ Ico q (L - 1), fac j := Finset.dvd_prod_of_mem fac hi
      rw [hpre_eq] at hdiv
      have hf1 : fac i = 1 := Nat.eq_one_of_dvd_one hdiv
      exact (choose_add_succ_eq_one_iff _ _).mp hf1
    rcases hlast_ab with ⟨hbL1, hbL⟩ | ⟨hbL1, hbL⟩
    · -- Subcase A: b (L - 1) = 0, b L = 2
      have hdL : d L = 2 := by
        change d L - d (L + 1) = 2 at hbL; rw [hL_end, Nat.sub_zero] at hbL; exact hbL
      have hconst : ∀ j, q + 1 ≤ j → j ≤ L → d j = 2 := by
        intro j hj1 hj2
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj2
        induction t generalizing j with
        | zero => rw [show j = L by omega]; exact hdL
        | succ t ih =>
          have hnext : d (j + 1) = 2 := ih (j + 1) (by omega) (by omega) (by omega)
          have hbj : b j = 0 := by
            by_cases hjl : j = L - 1
            · subst hjl; exact hbL1
            · have := hbi0 (j - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
              rwa [show j - 1 + 1 = j by omega] at this
          have hanti_j := htail_anti j (j + 1) (by omega) (by omega)
          change d j - d (j + 1) = 0 at hbj
          omega
      have hq2 : 2 ≤ q := by
        have h1 := hconst (q + 1) le_rfl (by omega)
        have h2 := diagonalOfList_normalForm_le_q q s (q + 1)
        change diagonalSequence p.parts (q + 1) = 2 at h1
        rw [hd] at h1; omega
      have hblocks_twos : diagBlocks q s = List.replicate B 2 := by
        apply List.ext_getElem (by simp [B])
        intro i hi1 hi2
        rw [List.getElem_replicate]
        have h1 := hconst (q + 1 + i) (by omega) (by omega)
        rw [show d (q + 1 + i) = diagonalSequence p.parts (q + 1 + i) from rfl, hd,
          diagonalOfList_normalForm_gt, List.getD_eq_getElem _ _ hi1] at h1
        exact h1
      have hnf : diagonalNormalForm q s = List.range' 1 q ++ List.replicate B 2 := by
        rw [diagonalNormalForm]; change List.range' 1 q ++ diagBlocks q s = _; rw [hblocks_twos]
      have hsum_s : ∑ j ∈ Icc 1 q, j * s j = 2 * B := by
        rw [← sum_diagBlocks, hblocks_twos, List.sum_const_nat]; ring
      by_cases hB2 : 2 ≤ B
      · left
        refine ⟨q, B, hq2, hB2, by omega, by rw [hd, hnf], ?_⟩
        let l1 : List ℕ := [q + B, q - 1 + B] ++ (List.range' 1 (q - 2)).reverse
        let l2 : List ℕ := (List.range' 3 (q - 2)).reverse ++ List.replicate (B + 1) 2 ++ [1]
        let l3 : List ℕ := (q + B) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (B + 1) 1)
        have h12 : (↑l1 : Multiset ℕ) ≠ ↑l2 := by
          intro h; have hc := congrArg Multiset.card h
          simp only [l1, l2, Multiset.coe_card, List.length_append, List.length_cons,
            List.length_nil, List.length_reverse, List.length_range',
            List.length_replicate] at hc
          omega
        have h13 : (↑l1 : Multiset ℕ) ≠ ↑l3 := by
          intro h; have hc := congrArg Multiset.card h
          simp only [l1, l3, Multiset.coe_card, List.length_append, List.length_cons,
            List.length_nil, List.length_reverse, List.length_range',
            List.length_replicate] at hc
          omega
        have h23 : (↑l2 : Multiset ℕ) ≠ ↑l3 := by
          intro h
          have hmem : q + B ∈ (↑l3 : Multiset ℕ) := by simp [l3]
          rw [← h] at hmem
          simp only [l2, Multiset.mem_coe, List.mem_append, List.mem_reverse, List.mem_range'_1,
            List.mem_replicate, List.mem_singleton] at hmem
          rcases hmem with (⟨_, _⟩ | ⟨_, _⟩) | _ <;> omega
        have hcardS : ({(↑l1 : Multiset ℕ), ↑l2, ↑l3} : Finset (Multiset ℕ)).card = 3 := by
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        apply image_parts_eq_of_card p _ (by rw [hcard3, hcardS])
        intro x hx
        have hseq := diagonalSequence_staircase_append_twos q B hq2
        rcases mem_insert.mp hx with rfl | hx1
        · have hpos : ∀ a ∈ l1, 0 < a := by
            intro a ha
            simp only [l1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_reverse, List.mem_range'_1] at ha
            rcases ha with (rfl | rfl) | ⟨_, _⟩ <;> omega
          have hsum1 : l1.sum = n := by
            simp only [l1, List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.sum_reverse]
            have htri' : (List.range' 1 (q - 2)).sum = (q - 2) * (q - 1) / 2 := by
              have h0 : diagBlocks (q - 2) (fun _ => 0) = [] := by
                have hlen : (diagBlocks (q - 2) (fun _ => 0)).length = 0 := by
                  rw [length_diagBlocks]; simp
                exact List.eq_nil_of_length_eq_zero hlen
              have := sum_diagonalNormalForm (q - 2) (fun _ => 0)
              rw [diagonalNormalForm] at this
              change (List.range' 1 (q - 2) ++ diagBlocks (q - 2) (fun _ => 0)).sum = _ at this
              rw [h0, List.append_nil] at this
              simp only [mul_zero, sum_const_zero, add_zero] at this
              rw [this, show q - 2 + 1 = q - 1 by omega]
            rw [htri']
            have h2a : 2 ∣ (q - 2) * (q - 1) := by
              have := Nat.even_mul_succ_self (q - 2) |>.two_dvd
              rwa [show q - 2 + 1 = q - 1 by omega] at this
            have h2b : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
            have hmul : q * (q + 1) = (q - 2) * (q - 1) + 2 * (2 * q - 1) := by
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq2
              rw [show 2 + t - 2 = t by omega, show 2 + t - 1 = t + 1 by omega,
                show 2 * (2 + t) - 1 = 2 * t + 3 by omega]
              ring
            omega
          obtain ⟨β, hβ⟩ := partition_of_list l1 hpos hsum1
          exact ⟨β, mem_diagonalClass_iff.mpr (by rw [hβ, hseq.1, hd, hnf]), hβ⟩
        · rcases mem_insert.mp hx1 with rfl | hx2
          · have hpos : ∀ a ∈ l2, 0 < a := by
              intro a ha
              simp only [l2, List.mem_append, List.mem_reverse, List.mem_range'_1,
                List.mem_replicate, List.mem_singleton] at ha
              rcases ha with (⟨_, _⟩ | ⟨_, rfl⟩) | rfl <;> omega
            have hsum2 : l2.sum = n := by
              simp only [l2, List.sum_append, List.sum_reverse, List.sum_const_nat,
                List.sum_singleton]
              have hr3 : (List.range' 3 (q - 2)).sum + 3 = (List.range' 1 q).sum := by
                have hsplit3 : List.range' 1 q = [1, 2] ++ List.range' 3 (q - 2) := by
                  apply List.ext_getElem (by simp; omega)
                  intro i hi1 hi2
                  rcases i with _ | _ | i'
                  · simp
                  · simp
                  · simp; omega
                rw [hsplit3, List.sum_append]; simp; omega
              have := sum_diagonalNormalForm q s
              rw [hnf, List.sum_append, List.sum_const_nat] at this
              omega
            obtain ⟨β, hβ⟩ := partition_of_list l2 hpos hsum2
            exact ⟨β, mem_diagonalClass_iff.mpr (by rw [hβ, hseq.2.1, hd, hnf]), hβ⟩
          · rw [mem_singleton.mp hx2]
            have hpos : ∀ a ∈ l3, 0 < a := by
              intro a ha
              simp only [l3, List.mem_cons, List.mem_append, List.mem_reverse, List.mem_range'_1,
                List.mem_replicate] at ha
              rcases ha with rfl | (⟨_, _⟩ | ⟨_, rfl⟩) <;> omega
            have hsum3 : l3.sum = n := by
              simp only [l3, List.sum_cons, List.sum_append, List.sum_reverse, List.sum_const_nat]
              have hr2 : (List.range' 2 (q - 2)).sum + 1 + q = (List.range' 1 q).sum := by
                have hsplit2 : List.range' 1 q = [1] ++ List.range' 2 (q - 2) ++ [q] := by
                  apply List.ext_getElem (by simp; omega)
                  intro i hi1 hi2
                  rcases i with _ | i'
                  · simp
                  · by_cases hilt : i' < q - 2
                    · rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_right (by simp), List.getElem_range'_1,
                        List.getElem_range'_1]
                      simp; omega
                    · rw [List.getElem_append_right (by simp; omega), List.getElem_range'_1]
                      simp only [List.length_range'] at hi1
                      simp only [List.length_append, List.length_singleton, List.length_range']
                      have : i' + 1 - (1 + (q - 2)) = 0 := by omega
                      simp only [this, List.getElem_singleton]
                      omega
                rw [hsplit2, List.sum_append, List.sum_append]; simp; omega
              have := sum_diagonalNormalForm q s
              rw [hnf, List.sum_append, List.sum_const_nat] at this
              omega
            obtain ⟨β, hβ⟩ := partition_of_list l3 hpos hsum3
            exact ⟨β, mem_diagonalClass_iff.mpr (by rw [hβ, hseq.2.2, hd, hnf]), hβ⟩
      · right; right
        have hB1 : B = 1 := by omega
        have hLq1 : L - 1 = q := by omega
        have hbq : b q = 0 := hLq1 ▸ hbL1
        have hq_eq : q = 2 := by
          have h1 := hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)
          have h2 := hconst (q + 1) le_rfl (by omega)
          change d q - d (q + 1) = 0 at hbq
          omega
        have hn5 : n = 5 := by rw [← hsum, hsum_s, hq_eq, hB1]
        subst hn5
        have hnf5 : diagonalNormalForm q s = [1, 2, 2] := by rw [hnf, hq_eq, hB1]; decide
        refine ⟨by rw [hd, hnf5], ?_⟩
        apply image_parts_eq_of_card p _ (by rw [hcard3]; decide)
        intro x hx
        rcases mem_insert.mp hx with rfl | hx1
        · obtain ⟨β, hβ⟩ := partition_of_list (n := 5) [3, 2] (by simp) (by decide)
          refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
          rw [hd, hnf5]
          exact diagonalSequence_concrete β [1, 2, 2] (Or.inr fun m hm1 hm2 => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
            interval_cases m <;> decide) (fun m hm => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
            interval_cases m <;> decide)
        · rcases mem_insert.mp hx1 with rfl | hx2
          · obtain ⟨β, hβ⟩ := partition_of_list (n := 5) [3, 1, 1] (by simp) (by decide)
            refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
            rw [hd, hnf5]
            exact diagonalSequence_concrete β [1, 2, 2] (Or.inr fun m hm1 hm2 => by
              rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
              interval_cases m <;> decide) (fun m hm => by
              rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
              interval_cases m <;> decide)
          · rw [mem_singleton.mp hx2]
            obtain ⟨β, hβ⟩ := partition_of_list (n := 5) [2, 2, 1] (by simp) (by decide)
            refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
            rw [hd, hnf5]
            exact diagonalSequence_concrete β [1, 2, 2] (Or.inr fun m hm1 hm2 => by
              rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
              interval_cases m <;> decide) (fun m hm => by
              rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
              interval_cases m <;> decide)
    · -- Subcase B: b (L - 1) = 1, b L = 1
      right; left
      have hLq1 : L - 1 = q := by
        by_contra hne
        have := hbi0 (L - 2) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [show L - 2 + 1 = L - 1 by omega] at this
        omega
      have hB1 : B = 1 := by omega
      have hdL : d L = 1 := by
        change d L - d (L + 1) = 1 at hbL; rw [hL_end, Nat.sub_zero] at hbL; exact hbL
      have hq_eq : q = 2 := by
        have h1 := hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)
        have hbq : d q - d (q + 1) = 1 := by
          have := hbL1; rw [hLq1] at this; exact this
        have hL' : q + 1 = L := by omega
        rw [hL', hdL] at hbq
        omega
      have hblocks_1 : diagBlocks q s = [1] := by
        apply List.ext_getElem (by simp [B, hB1])
        intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        have h1 : d L = 1 := hdL
        rw [show d L = diagonalSequence p.parts L from rfl, hd,
          show L = q + 1 + 0 by omega, diagonalOfList_normalForm_gt,
          List.getD_eq_getElem _ _ hi1] at h1
        simpa using h1
      have hnf4 : diagonalNormalForm q s = [1, 2, 1] := by
        rw [diagonalNormalForm]
        change List.range' 1 q ++ diagBlocks q s = _
        rw [hblocks_1, hq_eq]; decide
      have hn4 : n = 4 := by
        have h4 := sum_diagonalNormalForm q s
        rw [hnf4] at h4
        rw [← hsum, ← h4]
        decide
      subst hn4
      refine ⟨by rw [hd, hnf4], ?_⟩
      apply image_parts_eq_of_card p _ (by rw [hcard3]; decide)
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · obtain ⟨β, hβ⟩ := partition_of_list (n := 4) [3, 1] (by simp) (by decide)
        refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
        rw [hd, hnf4]
        exact diagonalSequence_concrete β [1, 2, 1] (Or.inr fun m hm1 hm2 => by
          rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
          interval_cases m; decide) (fun m hm => by
          rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
          interval_cases m <;> decide)
      · rcases mem_insert.mp hx1 with rfl | hx2
        · obtain ⟨β, hβ⟩ := partition_of_list (n := 4) [2, 2] (by simp) (by decide)
          refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
          rw [hd, hnf4]
          exact diagonalSequence_concrete β [1, 2, 1] (Or.inr fun m hm1 hm2 => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
            interval_cases m; decide) (fun m hm => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
            interval_cases m <;> decide)
        · rw [mem_singleton.mp hx2]
          obtain ⟨β, hβ⟩ := partition_of_list (n := 4) [2, 1, 1] (by simp) (by decide)
          refine ⟨β, mem_diagonalClass_iff.mpr ?_, hβ⟩
          rw [hd, hnf4]
          exact diagonalSequence_concrete β [1, 2, 1] (Or.inr fun m hm1 hm2 => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm1
            interval_cases m; decide) (fun m hm => by
            rw [hβ]; simp only [List.length_cons, List.length_nil] at hm
            interval_cases m <;> decide)

/-! ### Part 4: Partitions in a diagonal class with `k > q` parts -/

private def VnWord (w : List ℕ) : Prop :=
  w.IsChain fun a b => b ≤ a + 1

private def wordsEndGe (k : ℕ) (M : Multiset ℕ) : Set (List ℕ) :=
  {w : List ℕ | (w : Multiset ℕ) = M ∧ VnWord w ∧ ∀ x ∈ w.getLast?, k ≤ x}

private def insertMins (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], v => List.replicate (v.headD 0) m
  | a :: w, v =>
    if a = m + 1 then
      List.replicate (v.headD 0) m ++ a :: insertMins m w v.tail
    else
      a :: insertMins m w v

private def extractGaps (m : ℕ) : List ℕ → ℕ → List ℕ
  | [], acc => [acc]
  | a :: w, acc =>
    if a = m then extractGaps m w (acc + 1)
    else if a = m + 1 then acc :: extractGaps m w 0
    else extractGaps m w acc

private theorem insertMins_filter (m : ℕ) (w v : List ℕ) (hw : ∀ x ∈ w, x ≠ m) :
    (insertMins m w v).filter (· ≠ m) = w := by
  induction w generalizing v with
  | nil =>
    simp [insertMins]
  | cons a w ih =>
    have ha : a ≠ m := hw a (List.mem_cons_self ..)
    have hw' : ∀ x ∈ w, x ≠ m := fun x hx => hw x (List.mem_cons_of_mem a hx)
    simp only [insertMins]
    split_ifs with h
    · rw [List.filter_append, List.filter_replicate]
      have hne : decide (a ≠ m) = true := decide_eq_true ha
      simp only [decide_eq_true_eq, ne_eq, not_true_eq_false, ↓reduceIte,
        List.nil_append, List.filter_cons, hne]
      exact congrArg (a :: ·) (ih v.tail hw')
    · have hne : decide (a ≠ m) = true := decide_eq_true ha
      simp only [List.filter_cons, hne]
      exact congrArg (a :: ·) (ih v hw')

private theorem vnWord_replicate (r m : ℕ) : VnWord (List.replicate r m) := by
  induction r with
  | zero => simp [VnWord]
  | succ r ih =>
    cases r with
    | zero => simp [VnWord]
    | succ r' =>
      rw [List.replicate_succ, List.replicate_succ, VnWord, List.isChain_cons_cons]
      exact ⟨by omega, ih⟩

private theorem extractGaps_length (m : ℕ) (w : List ℕ) (acc : ℕ) :
    (extractGaps m w acc).length = w.count (m + 1) + 1 := by
  induction w generalizing acc with
  | nil => simp [extractGaps]
  | cons a w ih =>
    simp only [extractGaps]
    split_ifs with h1 h2
    · rw [ih, List.count_cons_of_ne (by omega)]
    · rw [List.length_cons, ih, h2, List.count_cons_self]
    · rw [ih, List.count_cons_of_ne h2]

private theorem extractGaps_sum (m : ℕ) (w : List ℕ) (acc : ℕ) :
    (extractGaps m w acc).sum = acc + w.count m := by
  induction w generalizing acc with
  | nil => simp [extractGaps]
  | cons a w ih =>
    simp only [extractGaps]
    split_ifs with h1 h2
    · rw [ih, h1, List.count_cons_self]; omega
    · rw [List.sum_cons, ih, List.count_cons_of_ne (by omega)]; omega
    · rw [ih, List.count_cons_of_ne h1]

private theorem extractGaps_getLast_eq_zero (m : ℕ) (w : List ℕ) (acc : ℕ)
    (hge : ∀ x ∈ w, m ≤ x) (hvn : VnWord (List.replicate acc m ++ w))
    (hlast : ∀ x ∈ w.getLast?, x ≠ m) (hacc : w = [] → acc = 0) :
    (extractGaps m w acc).getLast? = some 0 := by
  induction w generalizing acc with
  | nil => simp [extractGaps, hacc rfl]
  | cons a w ih =>
    have ha_ge : m ≤ a := hge a (List.mem_cons_self ..)
    have hw_ge' : ∀ x ∈ w, m ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    simp only [extractGaps]
    split_ifs with h1 h2
    · subst a
      have hwn : w ≠ [] := by
        intro hw; subst hw; exact hlast m (by simp) rfl
      have hrep : List.replicate (acc + 1) m ++ w = List.replicate acc m ++ m :: w := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      exact ih (acc + 1) hw_ge' (hrep.symm ▸ hvn)
        (fun x hx => hlast x (by
          cases w with
          | nil => exact (hwn rfl).elim
          | cons b w' => simpa using hx))
        (fun hw => (hwn hw).elim)
    · subst a
      have hvn' : VnWord w := by
        have h1' : VnWord ((m + 1) :: w) := (List.isChain_append.mp hvn).2.1
        cases w with
        | nil => simp [VnWord]
        | cons b w' => exact (List.isChain_cons_cons.mp h1').2
      have hne : extractGaps m w 0 ≠ [] := by
        intro heq
        have := congrArg List.length heq
        rw [extractGaps_length] at this; simp at this
      have ih' := ih 0 hw_ge' (by simpa using hvn')
        (fun x hx => hlast x (by
          cases w with
          | nil => simp at hx
          | cons b w' => simpa using hx))
        (fun _ => rfl)
      cases hg : extractGaps m w 0 with
      | nil => exact (hne hg).elim
      | cons y ys => rw [hg] at ih'; simpa using ih'
    · have hacc0 : acc = 0 := by
        by_contra hne
        have hstep := (List.isChain_append.mp hvn).2.2 m
          (by rw [List.getLast?_replicate]; simp [hne]) a rfl
        omega
      subst hacc0
      simp only [List.replicate_zero, List.nil_append] at hvn
      have hvn' : VnWord w := by
        cases w with
        | nil => simp [VnWord]
        | cons b w' => exact (List.isChain_cons_cons.mp hvn).2
      exact ih 0 hw_ge' (by simpa using hvn')
        (fun x hx => hlast x (by
          cases w with
          | nil => simp at hx
          | cons b w' => simpa using hx))
        (fun _ => rfl)

private theorem insertMins_extractGaps (m : ℕ) (w : List ℕ) (hw_ge : ∀ x ∈ w, m ≤ x)
    (hvn : VnWord w) :
    insertMins m (w.filter (· ≠ m)) (extractGaps m w 0) = w := by
  suffices h : ∀ (acc : ℕ) (w : List ℕ), (∀ x ∈ w, m ≤ x) →
      VnWord (List.replicate acc m ++ w) →
      insertMins m (w.filter (· ≠ m)) (extractGaps m w acc) = List.replicate acc m ++ w by
    simpa using h 0 w hw_ge (by simpa using hvn)
  intro acc w
  induction w generalizing acc with
  | nil =>
    intro _ _
    simp [extractGaps, insertMins]
  | cons a w ih =>
    intro hge hchain
    have ha_ge : m ≤ a := hge a (List.mem_cons_self ..)
    have hw_ge' : ∀ x ∈ w, m ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    simp only [extractGaps]
    split_ifs with h1 h2
    · subst a
      rw [List.filter_cons_of_neg (by simp)]
      have hrep : List.replicate (acc + 1) m ++ w = List.replicate acc m ++ m :: w := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [← hrep] at hchain ⊢
      exact ih (acc + 1) hw_ge' hchain
    · subst a
      rw [List.filter_cons_of_pos (by simp), insertMins]
      simp only [↓reduceIte, List.headD_cons, List.tail_cons]
      have hchain' : VnWord w := by
        have h1' : VnWord ((m + 1) :: w) :=
          (List.isChain_append.mp hchain).2.1
        cases w with
        | nil => simp [VnWord]
        | cons b w' => exact (List.isChain_cons_cons.mp h1').2
      rw [ih 0 hw_ge' (by simpa using hchain'), List.replicate_zero, List.nil_append]
    · have hacc0 : acc = 0 := by
        by_contra hne
        have hgt : m + 1 < a := by omega
        have hstep := (List.isChain_append.mp hchain).2.2 m
          (by rw [List.getLast?_replicate]; simp [hne]) a rfl
        omega
      subst hacc0
      simp only [List.replicate_zero, List.nil_append] at hchain ⊢
      rw [List.filter_cons_of_pos (by simpa using h1), insertMins]
      simp only [h2, ↓reduceIte]
      have hchain' : VnWord w := by
        cases w with
        | nil => simp [VnWord]
        | cons b w' => exact (List.isChain_cons_cons.mp hchain).2
      rw [ih 0 hw_ge' (by simpa using hchain'), List.replicate_zero, List.nil_append]

private theorem extractGaps_insertMins (m : ℕ) (w v : List ℕ) (hw : ∀ x ∈ w, x ≠ m)
    (hlen : v.length = w.count (m + 1) + 1) :
    extractGaps m (insertMins m w v) 0 = v := by
  suffices h : ∀ (acc : ℕ) (w v : List ℕ), (∀ x ∈ w, x ≠ m) →
      v.length = w.count (m + 1) + 1 →
      extractGaps m (insertMins m w v) acc = (acc + v.headD 0) :: v.tail by
    have := h 0 w v hw hlen
    cases v with
    | nil => simp at hlen
    | cons x t => simpa using this
  intro acc w
  induction w generalizing acc with
  | nil =>
    intro v _ hlen
    cases v with
    | nil => simp at hlen
    | cons x t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.count_nil, zero_add] at hlen; omega)
      subst ht
      simp only [insertMins, List.headD_cons, List.tail_cons]
      have hrep : ∀ r acc, extractGaps m (List.replicate r m) acc = [acc + r] := by
        intro r; induction r with
        | zero => intro acc; simp [extractGaps]
        | succ r ihr => intro acc; simp [List.replicate_succ, extractGaps, ihr]; omega
      exact hrep x acc
  | cons a w ih =>
    intro v hw hlen
    have ha : a ≠ m := hw a (List.mem_cons_self ..)
    have hw' : ∀ x ∈ w, x ≠ m := fun x hx => hw x (List.mem_cons_of_mem a hx)
    cases v with
    | nil => simp at hlen
    | cons x t =>
      simp only [insertMins, List.headD_cons, List.tail_cons]
      split_ifs with h1
      · subst a
        have hrep_app : ∀ r l acc, extractGaps m (List.replicate r m ++ l) acc =
            extractGaps m l (acc + r) := by
          intro r; induction r with
          | zero => intro l acc; simp
          | succ r ihr =>
            intro l acc
            simp only [List.replicate_succ, List.cons_append, extractGaps, ↓reduceIte]
            rw [ihr l (acc + 1), show acc + 1 + r = acc + (r + 1) by omega]
        rw [hrep_app, extractGaps]
        simp only [show m + 1 ≠ m by omega, ↓reduceIte]
        rw [ih 0 t hw' (by
          simp only [List.length_cons, List.count_cons_self] at hlen; omega)]
        cases t with
        | nil => simp only [List.length_cons, List.length_nil, List.count_cons_self] at hlen; omega
        | cons y t' => simp
      · rw [extractGaps]
        simp only [ha, h1, ↓reduceIte]
        have hlen' : (x :: t).length = w.count (m + 1) + 1 := by
          rw [List.count_cons_of_ne h1] at hlen; exact hlen
        exact ih acc (x :: t) hw' hlen'

private theorem insertMins_count (m : ℕ) (w v : List ℕ) (hw : ∀ x ∈ w, x ≠ m)
    (hlen : v.length = w.count (m + 1) + 1) :
    ((insertMins m w v : List ℕ) : Multiset ℕ) =
      (w : Multiset ℕ) + Multiset.replicate v.sum m := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp at hlen
    | cons x t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.count_nil, zero_add] at hlen; omega)
      subst ht
      simp [insertMins, Multiset.coe_replicate]
  | cons a w ih =>
    have ha : a ≠ m := hw a (List.mem_cons_self ..)
    have hw' : ∀ x ∈ w, x ≠ m := fun x hx => hw x (List.mem_cons_of_mem a hx)
    cases v with
    | nil => simp at hlen
    | cons x t =>
      simp only [insertMins, List.headD_cons, List.tail_cons]
      split_ifs with h1
      · subst a
        rw [← Multiset.coe_add, Multiset.coe_replicate]
        change Multiset.replicate x m + ((m + 1) ::ₘ (insertMins m w t : Multiset ℕ)) =
          ((m + 1) ::ₘ (w : Multiset ℕ)) + Multiset.replicate (x :: t).sum m
        rw [ih t hw' (by simp only [List.length_cons, List.count_cons_self] at hlen; omega)]
        simp only [List.sum_cons, Multiset.replicate_add, Multiset.cons_add, Multiset.add_cons]
        ac_rfl
      · change (a ::ₘ (insertMins m w (x :: t) : Multiset ℕ)) =
          (a ::ₘ (w : Multiset ℕ)) + Multiset.replicate (x :: t).sum m
        have hlen' : (x :: t).length = w.count (m + 1) + 1 := by
          rw [List.count_cons_of_ne h1] at hlen; exact hlen
        rw [ih (x :: t) hw' hlen', Multiset.cons_add]

private theorem insertMins_vnWord (m : ℕ) (w v : List ℕ) (hw_gt : ∀ x ∈ w, m < x)
    (hvn : VnWord w) (hlen : v.length = w.count (m + 1) + 1) :
    VnWord (insertMins m w v) := by
  induction w generalizing v with
  | nil =>
    simp only [insertMins]
    exact vnWord_replicate _ m
  | cons a w ih =>
    have ha_gt : m < a := hw_gt a (List.mem_cons_self ..)
    have hw_gt' : ∀ x ∈ w, m < x := fun x hx => hw_gt x (List.mem_cons_of_mem a hx)
    have hvn' : VnWord w := by
      cases w with
      | nil => simp [VnWord]
      | cons b w' => exact (List.isChain_cons_cons.mp hvn).2
    cases v with
    | nil => simp at hlen
    | cons x t =>
      simp only [insertMins, List.headD_cons, List.tail_cons]
      split_ifs with h1
      · subst a
        have htail := ih t hw_gt' hvn'
          (by simp only [List.length_cons, List.count_cons_self] at hlen; omega)
        have hcons : VnWord ((m + 1) :: insertMins m w t) := by
          cases hrec : insertMins m w t with
          | nil => simp [VnWord]
          | cons b r =>
            rw [VnWord, List.isChain_cons_cons]
            refine ⟨?_, hrec ▸ htail⟩
            have hhead_le : b ≤ m + 2 := by
              by_cases hb : b = m
              · omega
              · have hfilt := insertMins_filter m w t (fun y hy => by have := hw_gt' y hy; omega)
                rw [hrec, List.filter_cons_of_pos (by simpa using hb)] at hfilt
                cases w with
                | nil => simp at hfilt
                | cons c w' =>
                  have hbc : b = c := by injection hfilt
                  have hmc : c ≤ (m + 1) + 1 := (List.isChain_cons_cons.mp hvn).1
                  omega
            omega
        rw [VnWord, List.isChain_append]
        refine ⟨vnWord_replicate x m, hcons, ?_⟩
        intro u hu z hz
        cases x with
        | zero => simp at hu
        | succ x' =>
          simp only [List.getLast?_replicate, Nat.succ_ne_zero, ↓reduceIte,
            Option.mem_def, Option.some.injEq] at hu
          subst hu
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz; subst hz
          omega
      · have hlen' : (x :: t).length = w.count (m + 1) + 1 := by
          rw [List.count_cons_of_ne h1] at hlen; exact hlen
        have htail := ih (x :: t) hw_gt' hvn' hlen'
        cases hrec : insertMins m w (x :: t) with
        | nil => simp [VnWord]
        | cons b r =>
          rw [VnWord, List.isChain_cons_cons]
          refine ⟨?_, hrec ▸ htail⟩
          by_cases hb : b = m
          · omega
          · have hfilt := insertMins_filter m w (x :: t) (fun y hy => by have := hw_gt' y hy; omega)
            rw [hrec, List.filter_cons_of_pos (by simpa using hb)] at hfilt
            cases w with
            | nil => simp at hfilt
            | cons c w' =>
              have hbc : b = c := by injection hfilt
              have hac : c ≤ a + 1 := (List.isChain_cons_cons.mp hvn).1
              omega

private theorem insertMins_getLast? (m : ℕ) (w v : List ℕ)
    (hlen : v.length = w.count (m + 1) + 1) (hvlast : v.getLast? = some 0) :
    (insertMins m w v).getLast? = w.getLast? := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp at hlen
    | cons x t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.count_nil, zero_add] at hlen; omega)
      subst ht
      simp only [List.getLast?_singleton, Option.some.injEq] at hvlast
      subst hvlast
      simp [insertMins]
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons x t =>
      simp only [insertMins, List.headD_cons, List.tail_cons]
      split_ifs with h1
      · subst a
        have htne : t ≠ [] := by
          intro ht; subst ht
          simp only [List.length_cons, List.length_nil, List.count_cons_self] at hlen; omega
        have htl : t.getLast? = some 0 := by
          cases t with
          | nil => exact (htne rfl).elim
          | cons y t' => simpa using hvlast
        have ih' := ih t (by simp only [List.length_cons, List.count_cons_self] at hlen; omega) htl
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        cases hrec : insertMins m w t with
        | nil =>
          rw [hrec] at ih'
          cases w with
          | nil => simp
          | cons b w' =>
            have := List.getLast?_eq_none_iff.mp ih'.symm
            simp at this
        | cons b r =>
          rw [hrec] at ih'
          cases w with
          | nil => simp at ih'
          | cons b' w' => simpa using ih'
      · have hlen' : (x :: t).length = w.count (m + 1) + 1 := by
          rw [List.count_cons_of_ne h1] at hlen; exact hlen
        have ih' := ih (x :: t) hlen' hvlast
        cases hrec : insertMins m w (x :: t) with
        | nil =>
          rw [hrec] at ih'
          cases w with
          | nil => simp
          | cons b w' =>
            have := List.getLast?_eq_none_iff.mp ih'.symm
            simp at this
        | cons b r =>
          rw [hrec] at ih'
          cases w with
          | nil => simp at ih'
          | cons b' w' => simpa using ih'

private theorem filter_vnWord_of_min (m : ℕ) (w : List ℕ) (hw_ge : ∀ x ∈ w, m ≤ x)
    (hvn : VnWord w) : VnWord (w.filter (· ≠ m)) := by
  suffices h : ∀ (w : List ℕ), (∀ x ∈ w, m ≤ x) → VnWord w →
      VnWord (w.filter (· ≠ m)) ∧
        (∀ a r, w = a :: r → a = m → ∀ b ∈ (r.filter (· ≠ m)).head?, b = m + 1) by
    exact (h w hw_ge hvn).1
  intro w
  induction w with
  | nil => intro _ _; exact ⟨by simp [VnWord], fun _ _ h => by simp at h⟩
  | cons a w ih =>
    intro hge hchain
    have hw_ge' : ∀ x ∈ w, m ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hvn' : VnWord w := by
      cases w with
      | nil => simp [VnWord]
      | cons b w' => exact (List.isChain_cons_cons.mp hchain).2
    obtain ⟨ih1, ih2⟩ := ih hw_ge' hvn'
    by_cases ha : a = m
    · subst a
      rw [List.filter_cons_of_neg (by simp)]
      refine ⟨ih1, fun a' r heq _ b hb => ?_⟩
      injection heq with _ hr; subst hr
      cases w with
      | nil => simp at hb
      | cons c w' =>
        have hmc : c ≤ m + 1 := (List.isChain_cons_cons.mp hchain).1
        have hcm : m ≤ c := hw_ge' c (List.mem_cons_self ..)
        by_cases hceq : c = m
        · exact ih2 c w' rfl hceq b (by simpa [hceq] using hb)
        · rw [List.filter_cons_of_pos (by simpa using hceq)] at hb
          simp only [List.head?_cons] at hb
          have hbc : b = c := Option.some.inj hb.symm
          omega
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      refine ⟨?_, fun a' r heq h' => by
        injection heq with ha'
        exact (ha (ha'.trans h')).elim⟩
      cases hfw : w.filter (· ≠ m) with
      | nil => simp [VnWord]
      | cons b r =>
        rw [VnWord, List.isChain_cons_cons]
        refine ⟨?_, hfw ▸ ih1⟩
        cases w with
        | nil => simp at hfw
        | cons c w' =>
          have hac : c ≤ a + 1 := (List.isChain_cons_cons.mp hchain).1
          by_cases hcm : c = m
          · have hbm : b = m + 1 := ih2 c w' rfl hcm b (by simp [hcm] at hfw; simp [hfw])
            have ha_gt : m + 1 ≤ a := by have := hge a (List.mem_cons_self ..); omega
            omega
          · rw [List.filter_cons_of_pos (by simpa using hcm)] at hfw
            injection hfw with hcb; subst hcb
            exact hac

private theorem finite_list_sum_eq (r a : ℕ) :
    ({v : List ℕ | v.length = r ∧ v.sum = a}).Finite := by
  let f : (Fin r → Fin (a + 1)) → List ℕ := fun g => List.ofFn fun i => (g i).val
  refine (Finset.univ.image f).finite_toSet.subset ?_
  rintro v ⟨hlen, hsum⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  refine ⟨fun i => ⟨v[i.val]'(by omega), by
    have := List.le_sum_of_mem (List.getElem_mem (show i.val < v.length by omega))
    omega⟩, ?_⟩
  apply List.ext_getElem (by simp [f, hlen])
  intro i hi1 hi2
  simp [f]

private theorem finite_wordsEndGe (k : ℕ) (M : Multiset ℕ) : (wordsEndGe k M).Finite :=
  (finite_list_sum_eq M.card M.sum).subset fun w hw =>
    ⟨by simpa using congrArg Multiset.card hw.1, by simpa using congrArg Multiset.sum hw.1⟩

private theorem ncard_iUnion_range {α : Type*} (m : ℕ) (F : ℕ → Set α)
    (hfin : ∀ i < m, (F i).Finite)
    (hdisj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (F i) (F j)) :
    Set.ncard (⋃ i ∈ Finset.range m, F i) = ∑ i ∈ Finset.range m, Set.ncard (F i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hunion : (⋃ i ∈ Finset.range (m + 1), F i) =
        (⋃ i ∈ Finset.range m, F i) ∪ F m := by
      ext x; simp only [Set.mem_iUnion, mem_range, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hxi⟩
        · exact Or.inr hxi
      · rintro (⟨i, hi, hxi⟩ | hxm)
        · exact ⟨i, by omega, hxi⟩
        · exact ⟨m, by omega, hxm⟩
    have hd : Disjoint (⋃ i ∈ Finset.range m, F i) (F m) := by
      rw [Set.disjoint_left]
      rintro x hx1 hx2
      simp only [Set.mem_iUnion, mem_range] at hx1
      obtain ⟨i, hi, hxi⟩ := hx1
      exact Set.disjoint_left.mp (hdisj i (by omega) m (by omega) (by omega)) hxi hx2
    have hfin1 : (⋃ i ∈ Finset.range m, F i).Finite := by
      have haux : ∀ k ≤ m, (⋃ i ∈ Finset.range k, F i).Finite := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hsub : (⋃ i ∈ Finset.range (k + 1), F i) =
              (⋃ i ∈ Finset.range k, F i) ∪ F k := by
            ext x; simp only [Set.mem_iUnion, mem_range, Set.mem_union]
            constructor
            · rintro ⟨i, hi, hxi⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact Or.inl ⟨i, hlt, hxi⟩
              · exact Or.inr hxi
            · rintro (⟨i, hi, hxi⟩ | hxk)
              · exact ⟨i, by omega, hxi⟩
              · exact ⟨k, by omega, hxk⟩
          rw [hsub]
          exact (ihk (by omega)).union (hfin k (by omega))
      exact haux m le_rfl
    rw [hunion, Set.ncard_union_eq hd hfin1 (hfin m (by omega)), Finset.sum_range_succ,
      ih (fun i hi => hfin i (by omega)) (fun i hi j hj => hdisj i (by omega) j (by omega))]

private theorem card_list_sum_eq (r a : ℕ) :
    Set.ncard {v : List ℕ | v.length = r ∧ v.sum = a} =
      if r = 0 then (if a = 0 then 1 else 0) else (a + r - 1).choose a := by
  induction r generalizing a with
  | zero =>
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · subst ha
      have hset : {v : List ℕ | v.length = 0 ∧ v.sum = 0} = {[]} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨hl, _⟩ => List.length_eq_zero_iff.mp hl, fun h => by rw [h]; simp⟩
      rw [hset, Set.ncard_singleton]; simp
    · have hset : {v : List ℕ | v.length = 0 ∧ v.sum = a} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hlen; rw [List.length_eq_zero_iff.mp hlen]; simp [Ne.symm ha]
      rw [hset, Set.ncard_empty]; simp [ha]
  | succ r ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases r with
    | zero =>
      have hset : {v : List ℕ | v.length = 1 ∧ v.sum = a} = {[a]} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hlen, hsum⟩
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
          simp at hsum; simp [hsum]
        · rintro rfl; simp
      rw [hset, Set.ncard_singleton]; simp
    | succ r' =>
      let S := {v : List ℕ | v.length = r' + 2 ∧ v.sum = a}
      have hbiUnion : S = ⋃ x ∈ Finset.range (a + 1),
          (fun t => x :: t) '' {t : List ℕ | t.length = r' + 1 ∧ t.sum = a - x} := by
        ext v
        simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Set.mem_image]
        constructor
        · rintro ⟨hlen, hsum⟩
          cases v with
          | nil => simp at hlen
          | cons x t =>
            simp only [List.length_cons, List.sum_cons] at hlen hsum
            exact ⟨x, by omega, t, ⟨by omega, by omega⟩, rfl⟩
        · rintro ⟨x, hx, t, ⟨hlen, hsum⟩, rfl⟩
          exact ⟨by simp [hlen], by simp [hsum]; omega⟩
      rw [show {v : List ℕ | v.length = r' + 1 + 1 ∧ v.sum = a} = S from rfl, hbiUnion]
      rw [ncard_iUnion_range]
      · simp_rw [Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        have hsum_eq : ∑ x ∈ range (a + 1),
            Set.ncard {t : List ℕ | t.length = r' + 1 ∧ t.sum = a - x} =
            ∑ y ∈ range (a + 1), (y + r').choose y := by
          rw [← Finset.sum_range_reflect (fun y => (y + r').choose y) (a + 1)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := mem_range.mp hx
          have hih := ih (a - x)
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hih
          rw [hih, show a - x + (r' + 1) - 1 = a - x + r' by omega,
            show a + 1 - 1 - x = a - x by omega]
        rw [hsum_eq]
        have hhockey : ∀ m, ∑ y ∈ range (m + 1), (y + r').choose y = (m + r' + 1).choose m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, show m + 1 + r' + 1 = (m + r' + 1) + 1 by omega,
              Nat.choose_succ_succ, show m + 1 + r' = m + r' + 1 by omega, add_comm]
        rw [hhockey a]
        exact congrArg (fun x => Nat.choose x a) (by omega)
      · intro x _
        exact (finite_list_sum_eq (r' + 1) (a - x)).image _
      · intro x _ y _ hxy
        rw [Set.disjoint_left]
        rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, h⟩
        exact hxy (List.cons.inj h).1.symm

private theorem ncard_wordsEndGe (k : ℕ) (q L : ℕ) (hqL : q ≤ L) (hkL : k ≤ L) (c : ℕ → ℕ)
    (hc_pos : ∀ i ∈ Ico q k, 1 ≤ c i) :
    Set.ncard (wordsEndGe k (∑ i ∈ Icc q L, Multiset.replicate (c i) i)) =
      (∏ i ∈ Ico q (min k L), (c i + c (i + 1) - 1).choose (c i)) *
        (∏ i ∈ Ico (max q k) L, (c i + c (i + 1)).choose (c i)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqL
  induction t generalizing q with
  | zero =>
    simp only [add_zero, Icc_self, sum_singleton]
    have hkq : k ≤ q := by omega
    have hIco1 : Ico q (min k q) = ∅ := Ico_eq_empty (by omega)
    have hIco2 : Ico (max q k) q = ∅ := Ico_eq_empty (by omega)
    rw [hIco1, hIco2, prod_empty, prod_empty, mul_one]
    have hset : wordsEndGe k (Multiset.replicate (c q) q) = {List.replicate (c q) q} := by
      ext w
      simp only [wordsEndGe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, _, _⟩
        have hmem : ∀ x ∈ w, x = q := fun x hx => by
          have : x ∈ (w : Multiset ℕ) := Multiset.mem_coe.mpr hx
          rw [hw] at this; exact Multiset.eq_of_mem_replicate this
        have hlen : w.length = c q := by
          have := congrArg Multiset.card hw; simpa using this
        exact List.eq_replicate_iff.mpr ⟨hlen, hmem⟩
      · rintro rfl
        refine ⟨rfl, vnWord_replicate (c q) q, fun x hx => ?_⟩
        rw [(List.mem_replicate.mp (List.mem_of_mem_getLast? hx)).2]
        omega
    rw [hset, Set.ncard_singleton]
  | succ t ih =>
    have hL : q + (t + 1) = (q + 1) + t := by omega
    let M := ∑ i ∈ Icc q (q + (t + 1)), Multiset.replicate (c i) i
    let M' := ∑ i ∈ Icc (q + 1) (q + (t + 1)), Multiset.replicate (c i) i
    have hM_split : M = Multiset.replicate (c q) q + M' := by
      simp only [M, M']
      have h1 : Icc q (q + (t + 1)) = insert q (Icc (q + 1) (q + (t + 1))) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp)]
    have hM'_ge : ∀ x ∈ M', q + 1 ≤ x := by
      intro x hx
      rw [Multiset.mem_sum] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      rw [Multiset.eq_of_mem_replicate hxi]
      exact (mem_Icc.mp hi).1
    have hM_ge : ∀ x ∈ M, q ≤ x := by
      intro x hx
      rw [hM_split, Multiset.mem_add] at hx
      rcases hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]
      · have := hM'_ge x hx; omega
    have hM'_count_succ : Multiset.count (q + 1) M' = c (q + 1) := by
      simp only [M']
      rw [Multiset.count_sum', Finset.sum_eq_single (q + 1)]
      · simp
      · intro i _ hi
        exact Multiset.count_eq_zero.mpr fun h => hi (Multiset.eq_of_mem_replicate h).symm
      · intro h; exact (h (mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
    have hM_count_q : Multiset.count q M = c q := by
      rw [hM_split, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : Multiset.count q M' = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := hM'_ge q h; omega)
      omega
    have hih := ih (q + 1) (fun i hi => hc_pos i (mem_Ico.mpr ⟨by
      have := (mem_Ico.mp hi).1; omega, (mem_Ico.mp hi).2⟩)) (by omega) (by omega)
    rw [← hL] at hih
    have hfilter_M' : ∀ w : List ℕ, (w : Multiset ℕ) = M →
        ((w.filter (· ≠ q) : List ℕ) : Multiset ℕ) = M' := by
      intro w hw
      have h1 : ((w.filter (· ≠ q) : List ℕ) : Multiset ℕ) = M.filter (· ≠ q) := by
        rw [← hw]; exact (Multiset.filter_coe (· ≠ q) w).symm
      rw [h1, hM_split, Multiset.filter_add]
      have hq0 : (Multiset.replicate (c q) q).filter (· ≠ q) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        simp [Multiset.eq_of_mem_replicate ha]
      have hM'f : M'.filter (· ≠ q) = M' := by
        rw [Multiset.filter_eq_self]
        intro x hx; have := hM'_ge x hx; omega
      rw [hq0, zero_add, hM'f]
    by_cases hqk : q < k
    · -- Case q < k: q is not allowed at the end
      let G := {v : List ℕ | v.length = c (q + 1) ∧ v.sum = c q}
      have hbij : Set.ncard (wordsEndGe k M) = Set.ncard (wordsEndGe k M' ×ˢ G) := by
        refine Set.ncard_congr (fun w _ => (w.filter (· ≠ q), (extractGaps q w 0).dropLast))
          ?_ ?_ ?_
        · intro w hw
          rcases hw with ⟨hwM, hvn, hlast⟩
          have hw_ge : ∀ x ∈ w, q ≤ x := fun x hx => hM_ge x (hwM ▸ Multiset.mem_coe.mpr hx)
          have hfwM : ((w.filter (· ≠ q) : List ℕ) : Multiset ℕ) = M' := hfilter_M' w hwM
          have hvn' : VnWord (w.filter (· ≠ q)) := filter_vnWord_of_min q w hw_ge hvn
          have hlast_ne : ∀ x ∈ w.getLast?, x ≠ q := fun x hx => by
            have := hlast x hx; omega
          have hgl0 : (extractGaps q w 0).getLast? = some 0 :=
            extractGaps_getLast_eq_zero q w 0 hw_ge (by simpa using hvn) hlast_ne (fun _ => rfl)
          have hflast : ∀ x ∈ (w.filter (· ≠ q)).getLast?, k ≤ x := by
            intro x hx
            have hgl : (insertMins q (w.filter (· ≠ q)) (extractGaps q w 0)).getLast? =
                (w.filter (· ≠ q)).getLast? := by
              refine insertMins_getLast? q (w.filter (· ≠ q)) (extractGaps q w 0) ?_ hgl0
              rw [extractGaps_length]
              congr 1
              have hcnt1 : w.count (q + 1) = Multiset.count (q + 1) M := by
                rw [← hwM, Multiset.coe_count]
              have hcnt2 : (w.filter (· ≠ q)).count (q + 1) = Multiset.count (q + 1) M' := by
                rw [← hfwM, Multiset.coe_count]
              rw [hcnt1, hcnt2, hM_split, Multiset.count_add,
                Multiset.count_eq_zero.mpr (fun h => by
                  have := Multiset.eq_of_mem_replicate h; omega), zero_add]
            rw [insertMins_extractGaps q w hw_ge hvn] at hgl
            exact hlast x (hgl.symm ▸ hx)
          refine ⟨⟨hfwM, hvn', hflast⟩, ?_, ?_⟩
          · rw [List.length_dropLast, extractGaps_length, Nat.add_sub_cancel]
            have : w.count (q + 1) = Multiset.count (q + 1) M := by
              rw [← hwM, Multiset.coe_count]
            rw [this, hM_split, Multiset.count_add,
              Multiset.count_eq_zero.mpr (fun h => by
                have := Multiset.eq_of_mem_replicate h; omega), zero_add, hM'_count_succ]
          · have hne : extractGaps q w 0 ≠ [] := by
              intro h; have := congrArg List.length h; rw [extractGaps_length] at this; simp at this
            have hdl := List.dropLast_append_getLast hne
            have hgl_val : (extractGaps q w 0).getLast hne = 0 := by
              have := List.getLast?_eq_some_getLast hne
              rw [hgl0] at this; exact (Option.some.inj this).symm
            have hsum_all := congrArg List.sum hdl
            rw [List.sum_append, List.sum_singleton, hgl_val, add_zero, extractGaps_sum,
              zero_add] at hsum_all
            have hcnt_q : w.count q = Multiset.count q M := by rw [← hwM, Multiset.coe_count]
            rw [hsum_all, hcnt_q, hM_count_q]
        · intro w₁ w₂ hw₁ hw₂ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          have hw₁_ge : ∀ x ∈ w₁, q ≤ x := fun x hx => hM_ge x (hw₁.1 ▸ Multiset.mem_coe.mpr hx)
          have hw₂_ge : ∀ x ∈ w₂, q ≤ x := fun x hx => hM_ge x (hw₂.1 ▸ Multiset.mem_coe.mpr hx)
          have hgl1 : (extractGaps q w₁ 0).getLast? = some 0 :=
            extractGaps_getLast_eq_zero q w₁ 0 hw₁_ge (by simpa using hw₁.2.1)
              (fun x hx => by have := hw₁.2.2 x hx; omega) (fun _ => rfl)
          have hgl2 : (extractGaps q w₂ 0).getLast? = some 0 :=
            extractGaps_getLast_eq_zero q w₂ 0 hw₂_ge (by simpa using hw₂.2.1)
              (fun x hx => by have := hw₂.2.2 x hx; omega) (fun _ => rfl)
          have hgaps_eq : extractGaps q w₁ 0 = extractGaps q w₂ 0 := by
            have hne1 : extractGaps q w₁ 0 ≠ [] := by
              intro h; have := congrArg List.length h; rw [extractGaps_length] at this; simp at this
            have hne2 : extractGaps q w₂ 0 ≠ [] := by
              intro h; have := congrArg List.length h; rw [extractGaps_length] at this; simp at this
            have hd1 := List.dropLast_append_getLast hne1
            have hd2 := List.dropLast_append_getLast hne2
            have hv1 : (extractGaps q w₁ 0).getLast hne1 = 0 := by
              have := List.getLast?_eq_some_getLast hne1
              rw [hgl1] at this; exact (Option.some.inj this).symm
            have hv2 : (extractGaps q w₂ 0).getLast hne2 = 0 := by
              have := List.getLast?_eq_some_getLast hne2
              rw [hgl2] at this; exact (Option.some.inj this).symm
            rw [← hd1, ← hd2, h2, hv1, hv2]
          rw [← insertMins_extractGaps q w₁ hw₁_ge hw₁.2.1,
            ← insertMins_extractGaps q w₂ hw₂_ge hw₂.2.1, h1, hgaps_eq]
        · rintro ⟨w', v⟩ ⟨⟨hw'M, hvn', hlast'⟩, hvlen, hvsum⟩
          have hw'_gt : ∀ x ∈ w', q < x := fun x hx => by
            have := hM'_ge x (hw'M ▸ Multiset.mem_coe.mpr hx); omega
          have hw'_ne : ∀ x ∈ w', x ≠ q := fun x hx => by have := hw'_gt x hx; omega
          have hcnt : w'.count (q + 1) = c (q + 1) := by
            rw [← Multiset.coe_count, hw'M, hM'_count_succ]
          have hvlen' : (v ++ [0]).length = w'.count (q + 1) + 1 := by
            simp [hvlen, hcnt]
          refine ⟨insertMins q w' (v ++ [0]), ?_, ?_⟩
          · refine ⟨?_, insertMins_vnWord q w' (v ++ [0]) hw'_gt hvn' hvlen', ?_⟩
            · rw [insertMins_count q w' (v ++ [0]) hw'_ne hvlen', hw'M, hM_split]
              simp [hvsum, add_comm]
            · intro x hx
              rw [insertMins_getLast? q w' (v ++ [0]) hvlen' (by simp)] at hx
              exact hlast' x hx
          · ext1
            · exact insertMins_filter q w' (v ++ [0]) hw'_ne
            · dsimp only
              rw [extractGaps_insertMins q w' (v ++ [0]) hw'_ne hvlen', List.dropLast_concat]
      rw [hbij, Set.ncard_prod, hih, card_list_sum_eq]
      have hcq1 : 1 ≤ c q := hc_pos q (mem_Ico.mpr ⟨le_rfl, hqk⟩)
      have hcard_choose : (if c (q + 1) = 0 then (if c q = 0 then 1 else 0)
          else (c q + c (q + 1) - 1).choose (c q)) = (c q + c (q + 1) - 1).choose (c q) := by
        split_ifs with h0 h1
        · omega
        · rw [h0, add_zero, Nat.choose_eq_zero_of_lt (by omega)]
        · rfl
      rw [hcard_choose]
      have hIco1 : Ico q (min k (q + (t + 1))) =
          insert q (Ico (q + 1) (min k (q + (t + 1)))) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      have hmax : max q k = max (q + 1) k := by omega
      rw [hIco1, prod_insert (by simp), hmax]
      ring
    · -- Case k ≤ q: q is allowed at the end
      let G := {v : List ℕ | v.length = c (q + 1) + 1 ∧ v.sum = c q}
      have hbij : Set.ncard (wordsEndGe k M) = Set.ncard (wordsEndGe k M' ×ˢ G) := by
        refine Set.ncard_congr (fun w _ => (w.filter (· ≠ q), extractGaps q w 0)) ?_ ?_ ?_
        · intro w hw
          rcases hw with ⟨hwM, hvn, _⟩
          have hw_ge : ∀ x ∈ w, q ≤ x := fun x hx => hM_ge x (hwM ▸ Multiset.mem_coe.mpr hx)
          have hfwM : ((w.filter (· ≠ q) : List ℕ) : Multiset ℕ) = M' := hfilter_M' w hwM
          have hvn' : VnWord (w.filter (· ≠ q)) := filter_vnWord_of_min q w hw_ge hvn
          refine ⟨⟨hfwM, hvn', fun x hx => by
            have := hM'_ge x (hfwM ▸ Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx))
            omega⟩, ?_, ?_⟩
          · rw [extractGaps_length]
            congr 1
            have : w.count (q + 1) = Multiset.count (q + 1) M := by rw [← hwM, Multiset.coe_count]
            rw [this, hM_split, Multiset.count_add,
              Multiset.count_eq_zero.mpr (fun h => by
                have := Multiset.eq_of_mem_replicate h; omega), zero_add, hM'_count_succ]
          · rw [extractGaps_sum, zero_add, ← Multiset.coe_count, hwM, hM_count_q]
        · intro w₁ w₂ hw₁ hw₂ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          have hw₁_ge : ∀ x ∈ w₁, q ≤ x := fun x hx => hM_ge x (hw₁.1 ▸ Multiset.mem_coe.mpr hx)
          have hw₂_ge : ∀ x ∈ w₂, q ≤ x := fun x hx => hM_ge x (hw₂.1 ▸ Multiset.mem_coe.mpr hx)
          rw [← insertMins_extractGaps q w₁ hw₁_ge hw₁.2.1,
            ← insertMins_extractGaps q w₂ hw₂_ge hw₂.2.1, h1, h2]
        · rintro ⟨w', v⟩ ⟨⟨hw'M, hvn', _⟩, hvlen, hvsum⟩
          have hw'_gt : ∀ x ∈ w', q < x := fun x hx => by
            have := hM'_ge x (hw'M ▸ Multiset.mem_coe.mpr hx); omega
          have hw'_ne : ∀ x ∈ w', x ≠ q := fun x hx => by have := hw'_gt x hx; omega
          have hcnt : w'.count (q + 1) = c (q + 1) := by
            rw [← Multiset.coe_count, hw'M, hM'_count_succ]
          have hvlen' : v.length = w'.count (q + 1) + 1 := by rw [hvlen, hcnt]
          refine ⟨insertMins q w' v, ?_, ?_⟩
          · have hM_ins : ((insertMins q w' v : List ℕ) : Multiset ℕ) = M := by
              rw [insertMins_count q w' v hw'_ne hvlen', hw'M, hvsum, hM_split, add_comm]
            refine ⟨hM_ins, insertMins_vnWord q w' v hw'_gt hvn' hvlen', fun x hx => ?_⟩
            have := hM_ge x (hM_ins ▸ Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx))
            omega
          · ext1
            · exact insertMins_filter q w' v hw'_ne
            · exact extractGaps_insertMins q w' v hw'_ne hvlen'
      rw [hbij, Set.ncard_prod, hih, card_list_sum_eq]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hIco1 : Ico q (min k (q + (t + 1))) = ∅ := Ico_eq_empty (by omega)
      have hIco1' : Ico (q + 1) (min k (q + (t + 1))) = ∅ := Ico_eq_empty (by omega)
      have hIco2 : Ico (max q k) (q + (t + 1)) =
          insert q (Ico (max (q + 1) k) (q + (t + 1))) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco1, hIco1', prod_empty, one_mul, one_mul, hIco2, prod_insert (by simp),
        show c q + (c (q + 1) + 1) - 1 = c q + c (q + 1) by omega]
      ring

private theorem colLen_zero_ofPartition {n : ℕ} (β : Nat.Partition n) :
    (YoungDiagram.ofPartition β).colLen 0 = β.parts.card := by
  have h1 : (YoungDiagram.ofPartition β).rowLens.length = (YoungDiagram.ofPartition β).colLen 0 :=
    YoungDiagram.length_rowLens
  rw [← h1, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  simp

private theorem rowLen_eq_zero_of_ge_colLen (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

private def rowEndsList {n : ℕ} (β : Nat.Partition n) (L : ℕ) : List ℕ :=
  (List.range (L + 1)).map fun i => (YoungDiagram.ofPartition β).rowLen i + i

private theorem rowEndsList_count {n : ℕ} (β : Nat.Partition n) (q L : ℕ)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence β.parts j = j)
    (hq' : diagonalSequence β.parts (q + 1) ≠ q + 1)
    (hL' : diagonalSequence β.parts (L + 1) = 0) :
    ((rowEndsList β L : List ℕ) : Multiset ℕ) =
      ∑ i ∈ Icc q L, Multiset.replicate
        (diagonalSequence β.parts i - diagonalSequence β.parts (i + 1) + 1) i := by
  set d := diagonalSequence β.parts with hd_def
  have hqL : q ≤ L := by
    by_contra hlt
    have hmem : L + 1 ∈ Icc 1 q := mem_Icc.mpr ⟨by omega, by omega⟩
    have := hq (L + 1) hmem
    omega
  have hanti : ∀ m, q ≤ m → d (m + 1) ≤ d m := by
    have hq_next : d (q + 1) ≤ d q := by
      have hinc := (diagonalSequence_succ_le_and_antitone β q).1.1
      rw [← hd_def] at hinc
      have hdq : d q = q := by
        cases q with
        | zero => simp [hd_def, diagonalSequence_zero]
        | succ q' => exact hq (q' + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      omega
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction t with
    | zero => simpa using hq_next
    | succ t ih =>
      have := (diagonalSequence_succ_le_and_antitone β (q + t)).2
      rw [← hd_def] at this
      exact this ih
  have hge_count : ∀ m ≤ L + 1,
      ((range (L + 1)).filter fun i => m ≤ (YoungDiagram.ofPartition β).rowLen i + i).card =
        d m + (L + 1 - m) := by
    intro m hm
    have hsplit : (range (L + 1)).filter (fun i => m ≤ (YoungDiagram.ofPartition β).rowLen i + i) =
        ((range m).filter fun i => m ≤ (YoungDiagram.ofPartition β).rowLen i + i) ∪
          Ico m (L + 1) := by
      ext i
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      constructor
      · rintro ⟨hi, hle⟩
        by_cases him : i < m
        · exact Or.inl ⟨him, hle⟩
        · exact Or.inr ⟨by omega, hi⟩
      · rintro (⟨him, hle⟩ | ⟨hmi, hi⟩)
        · exact ⟨by omega, hle⟩
        · exact ⟨hi, by omega⟩
    have hdisj : Disjoint
        ((range m).filter fun i => m ≤ (YoungDiagram.ofPartition β).rowLen i + i)
        (Ico m (L + 1)) := by
      rw [disjoint_left]
      intro i hi1 hi2
      have := mem_range.mp (mem_filter.mp hi1).1
      have := (mem_Ico.mp hi2).1
      omega
    rw [hsplit, card_union_of_disjoint hdisj, Nat.card_Ico]
    congr 1
    cases m with
    | zero => simp [hd_def, diagonalSequence_zero]
    | succ m' =>
      rw [hd_def, diagonalSequence_succ_eq_card, Finset.Nat.antidiagonal_eq_map,
        filter_map, card_map]
      congr 1
      ext i
      simp only [mem_filter, mem_range]
      change (i < m' + 1 ∧ m' + 1 ≤ (YoungDiagram.ofPartition β).rowLen i + i) ↔
        (i < m' + 1 ∧ (i, m' - i) ∈ YoungDiagram.ofPartition β)
      rw [YoungDiagram.mem_iff_lt_rowLen]
      constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
  ext m
  rw [Multiset.coe_count, rowEndsList, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  have hlhs : ((List.range (L + 1)).filter
      ((fun x => x == m) ∘ fun i => (YoungDiagram.ofPartition β).rowLen i + i)).length =
      ((range (L + 1)).filter fun i => (YoungDiagram.ofPartition β).rowLen i + i = m).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_apply,
      beq_iff_eq, mem_filter, mem_range]
  rw [hlhs]
  have hrhs : Multiset.count m (∑ i ∈ Icc q L,
      Multiset.replicate (d i - d (i + 1) + 1) i) =
      if q ≤ m ∧ m ≤ L then d m - d (m + 1) + 1 else 0 := by
    rw [Multiset.count_sum']
    by_cases hm : q ≤ m ∧ m ≤ L
    · simp only [hm, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ hi
        exact Multiset.count_eq_zero.mpr fun h => hi (Multiset.eq_of_mem_replicate h).symm
      · intro h; exact (h (mem_Icc.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i hi
      have him : i ≠ m := fun h => hm (h ▸ mem_Icc.mp hi)
      exact Multiset.count_eq_zero.mpr fun h => him (Multiset.eq_of_mem_replicate h).symm
  rw [hrhs]
  by_cases hmL : m ≤ L
  · have hdiff :
        ((range (L + 1)).filter fun i => (YoungDiagram.ofPartition β).rowLen i + i = m).card +
          ((range (L + 1)).filter fun i => m + 1 ≤ (YoungDiagram.ofPartition β).rowLen i + i).card =
          ((range (L + 1)).filter fun i => m ≤ (YoungDiagram.ofPartition β).rowLen i + i).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext i; simp only [mem_union, mem_filter, mem_range]; omega
      · rw [disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hge_count m (by omega), hge_count (m + 1) (by omega)] at hdiff
    by_cases hqm : q ≤ m
    · simp only [hqm, hmL, and_self, ↓reduceIte]
      have := hanti m hqm
      omega
    · simp only [hqm, false_and, ↓reduceIte]
      have hdm : d m = m := by
        cases m with
        | zero => simp [d, diagonalSequence_zero]
        | succ m' => exact hq (m' + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hdm1 : d (m + 1) = m + 1 := hq (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      omega
  · simp only [hmL, and_false, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
    intro i hi hval
    have h0 := hge_count (L + 1) le_rfl
    rw [hL', Nat.sub_self, add_zero, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hi (by omega)

/-- **Partitions in a diagonal class with more parts than the initial staircase.** Let $\alpha$
be a partition of $n$ with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$,
and let $q, L \ge 0$ be integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$,
$d_L \ne 0$ and $d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then for every $k > q$ the
number of partitions of $n$ with exactly $k$ parts whose diagonal sequence equals
$\delta(\alpha)$ is
$$\binom{b_{k-1} + b_k}{b_{k-1} + 1} \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
\prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$

For $k > L$ both sides are $0$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 9. -/
public theorem card_diagonalClass_filter_card_parts_eq_of_lt {n : ℕ}
    (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hk : q < k) :
    ((diagonalClass p).filter fun β => β.parts.card = k).card =
      ((diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k) +
            (diagonalSequence p.parts k - diagonalSequence p.parts (k + 1))).choose
          (diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k + 1) *
        (∏ i ∈ Finset.Ico q (k - 1),
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) *
        ∏ i ∈ Finset.Ico k L,
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2))).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) := by
  set d := diagonalSequence p.parts with hd_def
  have hqL : q ≤ L := by
    by_contra hlt
    have := hq (L + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    omega
  have hanti : ∀ m, q ≤ m → d (m + 1) ≤ d m := by
    have hq_next : d (q + 1) ≤ d q := by
      have hinc := (diagonalSequence_succ_le_and_antitone p q).1.1
      rw [← hd_def] at hinc
      have hdq : d q = q := by
        cases q with
        | zero => simp [hd_def, diagonalSequence_zero]
        | succ q' => exact hq (q' + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      omega
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction t with
    | zero => simpa using hq_next
    | succ t ih =>
      have := (diagonalSequence_succ_le_and_antitone p (q + t)).2
      rw [← hd_def] at this
      exact this ih
  have hzero_ge : ∀ m, L < m → d m = 0 := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show L + 1 ≤ m by omega)
    clear hm
    induction t with
    | zero => simpa [hd_def] using hL'
    | succ t ih =>
      have := hanti (L + 1 + t) (by omega)
      rw [show L + 1 + (t + 1) = L + 1 + t + 1 by omega]
      omega
  by_cases hkL : L < k
  · -- Case k > L: both sides are 0
    have hlhs : ((diagonalClass p).filter fun β => β.parts.card = k).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro β hβ hcard
      have hdβ := mem_diagonalClass_iff.mp hβ
      have hpos : 0 < (YoungDiagram.ofPartition β).rowLen L := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
          colLen_zero_ofPartition]
        omega
      have hcell : (L, 0) ∈ YoungDiagram.ofPartition β :=
        YoungDiagram.mem_iff_lt_rowLen.mpr hpos
      have hge1 : 1 ≤ diagonalSequence β.parts (L + 1) := by
        rw [diagonalSequence_succ_eq_card]
        exact card_pos.mpr ⟨(L, 0), mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), hcell⟩⟩
      rw [hdβ, show diagonalSequence p.parts (L + 1) = d (L + 1) from rfl, hL'] at hge1; omega
    have hdk : d k = 0 := hzero_ge k hkL
    have hdk1 : d (k + 1) = 0 := hzero_ge (k + 1) (by omega)
    have hchoose0 : ((d (k - 1) - d k) + (d k - d (k + 1))).choose (d (k - 1) - d k + 1) = 0 := by
      rw [hdk, hdk1, Nat.sub_zero, Nat.sub_zero, add_zero]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    rw [hlhs, show ((diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k) +
      (diagonalSequence p.parts k - diagonalSequence p.parts (k + 1))).choose
      (diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k + 1) = 0 from hchoose0]
    simp
  · push Not at hkL
    let b (i : ℕ) := d i - d (i + 1)
    let c (i : ℕ) := if i < k then b i + 1 else b i
    let Mk : Multiset ℕ := ∑ i ∈ Icc q L, Multiset.replicate (c i) i
    let F : Multiset ℕ := ∑ i ∈ Icc q L, Multiset.replicate (b i + 1) i
    have hF_split : F = Mk + (List.range' k (L + 1 - k) : Multiset ℕ) := by
      ext m
      simp only [F, Mk, Multiset.count_add, Multiset.count_sum', Multiset.coe_count]
      have hcnt_range : (List.range' k (L + 1 - k)).count m = if k ≤ m ∧ m ≤ L then 1 else 0 := by
        by_cases hm : k ≤ m ∧ m ≤ L
        · simp only [hm, and_self, ↓reduceIte]
          exact List.Nodup.count (List.nodup_range') |>.trans (by
            simp [List.mem_range'_1]; omega)
        · simp only [hm, ↓reduceIte]
          rw [List.count_eq_zero, List.mem_range'_1]; omega
      rw [hcnt_range]
      by_cases hm : q ≤ m ∧ m ≤ L
      · rw [Finset.sum_eq_single m (fun i _ hi =>
            Multiset.count_eq_zero.mpr fun h => hi (Multiset.eq_of_mem_replicate h).symm)
            (fun h => (h (mem_Icc.mpr hm)).elim),
          Finset.sum_eq_single m (fun i _ hi =>
            Multiset.count_eq_zero.mpr fun h => hi (Multiset.eq_of_mem_replicate h).symm)
            (fun h => (h (mem_Icc.mpr hm)).elim)]
        simp only [Multiset.count_replicate_self, c]
        split_ifs <;> omega
      · have h0 : ∀ g : ℕ → ℕ,
            ∑ i ∈ Icc q L, Multiset.count m (Multiset.replicate (g i) i) = 0 := by
          intro g
          apply Finset.sum_eq_zero
          intro i hi
          have : i ≠ m := fun h => hm (h ▸ mem_Icc.mp hi)
          exact Multiset.count_eq_zero.mpr fun h => this (Multiset.eq_of_mem_replicate h).symm
        rw [h0 (fun i => b i + 1), h0 c]
        split_ifs with hkm
        · omega
        · rfl
    have hMk_card : Mk.card = k := by
      have hF_card : F.card = L + 1 := by
        have h := congrArg Multiset.card (rowEndsList_count p q L hq hq' hL')
        simpa [rowEndsList, F, b, d] using h.symm
      have h1 := congrArg Multiset.card hF_split
      simp only [Multiset.card_add, Multiset.coe_card, List.length_range'] at h1
      omega
    have hMk_sum : Mk.sum = n + ∑ i ∈ range k, i := by
      have hF_sum : F.sum = n + ∑ i ∈ range (L + 1), i := by
        have h := congrArg Multiset.sum (rowEndsList_count p q L hq hq' hL')
        rw [Multiset.sum_coe, rowEndsList] at h
        have hrows : ∑ i ∈ range (L + 1), (YoungDiagram.ofPartition p).rowLen i = n := by
          have hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ L + 1 := by
            by_contra hgt
            have hcell : (L, 0) ∈ YoungDiagram.ofPartition p :=
              YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
            have hge1 : 1 ≤ diagonalSequence p.parts (L + 1) := by
              rw [diagonalSequence_succ_eq_card]
              exact card_pos.mpr ⟨(L, 0), mem_filter.mpr
                ⟨Finset.mem_antidiagonal.mpr (by omega), hcell⟩⟩
            rw [show diagonalSequence p.parts (L + 1) = d (L + 1) from rfl, hL'] at hge1
            omega
          have hsum_row : ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
              (YoungDiagram.ofPartition p).rowLen i = n := by
            have hbi : (YoungDiagram.ofPartition p).cells =
                (range ((YoungDiagram.ofPartition p).colLen 0)).biUnion fun i =>
                  (range ((YoungDiagram.ofPartition p).rowLen i)).map
                    ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩ := by
              ext ⟨i, j⟩
              simp only [YoungDiagram.mem_cells, mem_biUnion, mem_range, mem_map]
              constructor
              · intro hij
                refine ⟨i, YoungDiagram.mem_iff_lt_colLen.mp
                  ((YoungDiagram.ofPartition p).isLowerSet
                    (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) hij),
                  j, YoungDiagram.mem_iff_lt_rowLen.mp hij, rfl⟩
              · rintro ⟨_, _, _, hj, h⟩
                cases h
                exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
            have hcard : (YoungDiagram.ofPartition p).cells.card =
                ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
                  (YoungDiagram.ofPartition p).rowLen i := by
              rw [hbi, card_biUnion]
              · simp
              · intro i₁ _ i₂ _ hne
                rw [Function.onFun, disjoint_left]
                rintro ⟨a, b⟩ h1 h2
                obtain ⟨_, _, h1'⟩ := mem_map.mp h1
                obtain ⟨_, _, h2'⟩ := mem_map.mp h2
                exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
            exact hcard.symm.trans (YoungDiagram.card_ofPartition p)
          rw [← Finset.sum_range_add_sum_Ico _ hcol, hsum_row]
          have h0 : ∑ i ∈ Ico ((YoungDiagram.ofPartition p).colLen 0) (L + 1),
              (YoungDiagram.ofPartition p).rowLen i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            exact rowLen_eq_zero_of_ge_colLen _ (mem_Ico.mp hi).1
          omega
        have hmap_sum : ((List.range (L + 1)).map fun i =>
            (YoungDiagram.ofPartition p).rowLen i + i).sum =
            ∑ i ∈ range (L + 1), ((YoungDiagram.ofPartition p).rowLen i + i) := by
          have : ∀ m (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
            intro m f; induction m with
            | zero => simp
            | succ m ih => rw [List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
          exact this (L + 1) _
        rw [hmap_sum, Finset.sum_add_distrib, hrows] at h
        simpa [F, b, d] using h.symm
      have h1 := congrArg Multiset.sum hF_split
      rw [Multiset.sum_add, Multiset.sum_coe] at h1
      have hrange_sum : (List.range' k (L + 1 - k)).sum = ∑ i ∈ Ico k (L + 1), i := by
        have : ∀ a t, (List.range' a t).sum = ∑ i ∈ Ico a (a + t), i := by
          intro a t; induction t with
          | zero => simp
          | succ t iht =>
            rw [List.range'_concat, List.sum_append, List.sum_singleton, iht,
              show a + (t + 1) = (a + t) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
            simp
        rw [this k (L + 1 - k), show k + (L + 1 - k) = L + 1 by omega]
      rw [hrange_sum] at h1
      have hsum_split := Finset.sum_range_add_sum_Ico (fun i => i) (show k ≤ L + 1 by omega)
      omega
    have hbij : ((diagonalClass p).filter fun β => β.parts.card = k).card =
        Set.ncard (wordsEndGe k Mk) := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun β _ => (rowEndsList β L).take k) ?_ ?_ ?_
      · intro β hβ
        rw [mem_coe, mem_filter] at hβ
        rcases hβ with ⟨hβcl, hβcard⟩
        have hdβ := mem_diagonalClass_iff.mp hβcl
        have hcol : (YoungDiagram.ofPartition β).colLen 0 = k :=
          (colLen_zero_ofPartition β).trans hβcard
        have hdrop : (rowEndsList β L).drop k = List.range' k (L + 1 - k) := by
          apply List.ext_getElem (by simp [rowEndsList])
          intro i hi1 hi2
          rw [List.getElem_drop]
          simp only [rowEndsList, List.getElem_map, List.getElem_range, List.getElem_range'_1]
          rw [rowLen_eq_zero_of_ge_colLen _ (by omega), zero_add]
        have htake_M : (((rowEndsList β L).take k : List ℕ) : Multiset ℕ) = Mk := by
          have hall := rowEndsList_count β q L (by simpa [hdβ] using hq)
            (by simpa [hdβ] using hq') (by simpa [hdβ] using hL')
          rw [show (∑ i ∈ Icc q L, Multiset.replicate
            (diagonalSequence β.parts i - diagonalSequence β.parts (i + 1) + 1) i) = F by
              simp only [F, b, d, hdβ]] at hall
          have hcat : ((rowEndsList β L).take k : Multiset ℕ) +
              ((rowEndsList β L).drop k : Multiset ℕ) = F := by
            rw [Multiset.coe_add, List.take_append_drop, hall]
          rw [hdrop, hF_split] at hcat
          exact add_right_cancel hcat
        have hvn_all : VnWord (rowEndsList β L) := by
          rw [VnWord, List.isChain_iff_getElem]
          intro i hi
          simp only [rowEndsList, List.getElem_map, List.getElem_range]
          have hanti_r := (YoungDiagram.ofPartition β).rowLen_anti i (i + 1) (Nat.le_succ i)
          omega
        have hvn_take : VnWord ((rowEndsList β L).take k) := by
          rw [VnWord, List.isChain_iff_getElem]
          intro i hi
          rw [List.getElem_take, List.getElem_take]
          exact List.isChain_iff_getElem.mp hvn_all i (by simp [rowEndsList] at hi ⊢; omega)
        have hlast_take : ∀ x ∈ ((rowEndsList β L).take k).getLast?, k ≤ x := by
          intro x hx
          have hlen_t : ((rowEndsList β L).take k).length = k := by simp [rowEndsList]; omega
          rw [List.getLast?_eq_getElem?, hlen_t, List.getElem?_eq_getElem (by omega),
            List.getElem_take] at hx
          simp only [rowEndsList, List.getElem_map, List.getElem_range, Option.mem_def,
            Option.some.injEq] at hx
          have hpos : 0 < (YoungDiagram.ofPartition β).rowLen (k - 1) := by
            rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
          omega
        exact ⟨htake_M, hvn_take, hlast_take⟩
      · intro β₁ β₂ hβ₁ hβ₂ heq
        rw [mem_coe, mem_filter] at hβ₁ hβ₂
        have hcol1 : (YoungDiagram.ofPartition β₁).colLen 0 = k :=
          (colLen_zero_ofPartition β₁).trans hβ₁.2
        have hcol2 : (YoungDiagram.ofPartition β₂).colLen 0 = k :=
          (colLen_zero_ofPartition β₂).trans hβ₂.2
        have hrow_eq : ∀ i, (YoungDiagram.ofPartition β₁).rowLen i =
            (YoungDiagram.ofPartition β₂).rowLen i := by
          intro i
          by_cases hi : i < k
          · have h1 := congrArg (fun l : List ℕ => l.getD i 0) heq
            rw [List.getD_eq_getElem _ _ (by simp [rowEndsList]; omega),
              List.getD_eq_getElem _ _ (by simp [rowEndsList]; omega),
              List.getElem_take, List.getElem_take] at h1
            simp only [rowEndsList, List.getElem_map, List.getElem_range] at h1
            omega
          · rw [rowLen_eq_zero_of_ge_colLen _ (by omega),
              rowLen_eq_zero_of_ge_colLen _ (by omega)]
        have hyd : YoungDiagram.ofPartition β₁ = YoungDiagram.ofPartition β₂ := by
          ext ⟨i, j⟩
          simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow_eq]
        have hsort_eq : β₁.parts.sort (· ≥ ·) = β₂.parts.sort (· ≥ ·) := by
          rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts β₁,
            ← YoungDiagram.rowLens_ofPartition_eq_sort_parts β₂, hyd]
        have hparts_eq : β₁.parts = β₂.parts := by
          rw [← Multiset.sort_eq (r := (· ≥ ·)) β₁.parts,
            ← Multiset.sort_eq (r := (· ≥ ·)) β₂.parts, hsort_eq]
        exact Nat.Partition.ext hparts_eq
      · intro u hu
        rcases hu with ⟨huM, hvn_u, hlast_u⟩
        have hlen_u : u.length = k := by
          have := congrArg Multiset.card huM; simpa [hMk_card] using this
        have hge_i : ∀ i (hi : i < k), i + 1 ≤ u[i]'(by omega) := by
          have hlast_val : k ≤ u[k - 1]'(by omega) := by
            have hgl : u.getLast? = some (u[k - 1]'(by omega)) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              congr 1; congr 1; omega
            exact hlast_u _ hgl
          intro i hi
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show i ≤ k - 1 by omega)
          induction t generalizing i with
          | zero =>
            have hik : i = k - 1 := by omega
            subst hik; omega
          | succ t iht =>
            have hnext := iht (i + 1) (by omega) (by omega)
            have hstep := List.isChain_iff_getElem.mp hvn_u i (by omega)
            omega
        let r : List ℕ := List.ofFn fun i : Fin k => u[i.val]'(by omega) - i.val
        have hr_pos : ∀ x ∈ r, 0 < x := by
          intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          have := hge_i i.val i.isLt
          omega
        have hr_anti : r.Pairwise (· ≥ ·) := by
          refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
          have hi' : i < k := by simp [r] at hi; omega
          have hj' : j < k := by simp [r] at hj; omega
          simp only [r, List.getElem_ofFn]
          have hle_ij : ∀ i j (hi' : i < k) (hj' : j < k), i ≤ j →
              u[i]'(by omega) - i ≥ u[j]'(by omega) - j := by
            intro i j hi' hj' hij'
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij'
            induction t generalizing i with
            | zero =>
              have : i = j := by omega
              subst this; exact le_rfl
            | succ t iht =>
              have hstep := List.isChain_iff_getElem.mp hvn_u i (by omega)
              have hnext := iht (i + 1) (by omega) (by omega) (by omega)
              omega
          exact hle_ij i j hi' hj' hij.le
        have hr_sum : r.sum = n := by
          have hsum_r : r.sum + ∑ i ∈ range k, i = u.sum := by
            have hr_eq : r.sum =
                ∑ i ∈ range k, (if hi : i < k then u[i]'(by omega) - i else 0) := by
              rw [List.sum_ofFn]
              trans (∑ i : Fin k, if hi : i.val < k then u[i.val]'(by omega) - i.val else 0)
              · refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
              · exact Fin.sum_univ_eq_sum_range
                  (fun i => if hi : i < k then u[i]'(by omega) - i else 0) k
            have hu_sum : u.sum = ∑ i ∈ range k, (if hi : i < k then u[i]'(by omega) else 0) := by
              have hof := List.sum_ofFn (f := fun i : Fin k => u[i.val]'(by omega))
              have heq_u : List.ofFn (fun i : Fin k => u[i.val]'(by omega)) = u := by
                apply List.ext_getElem (by simp [hlen_u]); intro i _ _; simp
              rw [heq_u] at hof
              rw [hof]
              trans (∑ i : Fin k, if hi : i.val < k then u[i.val]'(by omega) else 0)
              · refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
              · exact Fin.sum_univ_eq_sum_range
                  (fun i => if hi : i < k then u[i]'(by omega) else 0) k
            rw [hr_eq, ← Finset.sum_add_distrib, hu_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hik := mem_range.mp hi
            have hgi := hge_i i hik
            simp only [hik, ↓reduceDIte]; omega
          have hus : u.sum = Mk.sum := by simpa using congrArg Multiset.sum huM
          omega
        let β : Nat.Partition n :=
          ⟨↑r, fun hx => hr_pos _ (Multiset.mem_coe.mp hx), by simpa using hr_sum⟩
        have hβ_rowLen : ∀ i, (YoungDiagram.ofPartition β).rowLen i = r.getD i 0 := by
          intro i
          have hsort : β.parts.sort (· ≥ ·) = r := by
            have hperm : (β.parts.sort (· ≥ ·)).Perm r :=
              Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≥ ·)) β.parts)
            exact hperm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE hr_anti.sortedGE
          have hrow := YoungDiagram.rowLens_ofPartition_eq_sort_parts β
          have hmem_iff : ∀ j, (i, j) ∈ YoungDiagram.ofPartition β ↔ j < r.getD i 0 := by
            intro j
            rw [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens]
            by_cases hi : i < r.length
            · simp only [hsort, hi, exists_true_left, List.getD_eq_getElem _ _ hi]
            · simp [hsort, hi]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h1 := (hmem_iff ((YoungDiagram.ofPartition β).rowLen i)).mpr hlt
            exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp h1) (lt_irrefl _)
          · have h1 := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
            exact absurd ((hmem_iff (r.getD i 0)).mp h1) (lt_irrefl _)
        have hβ_rowEnds : rowEndsList β L = u ++ List.range' k (L + 1 - k) := by
          apply List.ext_getElem (by simp [rowEndsList, hlen_u]; omega)
          intro i hi1 hi2
          simp only [rowEndsList, List.getElem_map, List.getElem_range, hβ_rowLen]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by simp [r]; omega)]
            simp only [r, List.getElem_ofFn]
            have := hge_i i hik; omega
          · rw [List.getElem_append_right (by omega), List.getD_eq_default _ _ (by simp [r]; omega),
              List.getElem_range'_1]
            omega
        have hβ_diag : diagonalSequence β.parts = diagonalSequence p.parts := by
          have hβ_F : ((rowEndsList β L : List ℕ) : Multiset ℕ) = F := by
            rw [hβ_rowEnds, ← Multiset.coe_add, huM, hF_split]
          funext m
          cases m with
          | zero => simp [diagonalSequence_zero]
          | succ m' =>
            by_cases hmL : m' + 1 ≤ L + 1
            · have hcount_ge : ∀ (γ : Nat.Partition n),
                  ((rowEndsList γ L : List ℕ).filter (m' + 1 ≤ ·)).length =
                    diagonalSequence γ.parts (m' + 1) + (L + 1 - (m' + 1)) := by
                intro γ
                rw [rowEndsList, List.filter_map, List.length_map,
                  ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
                have hfilt : ((List.range (L + 1)).filter
                    ((fun x => decide (m' + 1 ≤ x)) ∘
                      fun a => (YoungDiagram.ofPartition γ).rowLen a + a)).toFinset =
                    ((range (m' + 1)).filter fun i =>
                      m' + 1 ≤ (YoungDiagram.ofPartition γ).rowLen i + i) ∪
                      Ico (m' + 1) (L + 1) := by
                  ext i
                  simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
                    Function.comp_apply, decide_eq_true_eq, mem_union, mem_filter, mem_range,
                    mem_Ico]
                  constructor
                  · rintro ⟨hi, hle⟩
                    by_cases him : i < m' + 1
                    · exact Or.inl ⟨him, hle⟩
                    · exact Or.inr ⟨by omega, hi⟩
                  · rintro (⟨him, hle⟩ | ⟨hmi, hi⟩)
                    · exact ⟨by omega, hle⟩
                    · exact ⟨hi, by omega⟩
                rw [hfilt, card_union_of_disjoint (by
                  rw [disjoint_left]; intro i h1 h2
                  have := mem_range.mp (mem_filter.mp h1).1
                  have := (mem_Ico.mp h2).1; omega), Nat.card_Ico]
                congr 1
                rw [diagonalSequence_succ_eq_card, Finset.Nat.antidiagonal_eq_map,
                  filter_map, card_map]
                congr 1; ext i
                simp only [mem_filter, mem_range]
                change (i < m' + 1 ∧ m' + 1 ≤ (YoungDiagram.ofPartition γ).rowLen i + i) ↔
                  (i < m' + 1 ∧ (i, m' - i) ∈ YoungDiagram.ofPartition γ)
                rw [YoungDiagram.mem_iff_lt_rowLen]
                constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
              have h1 := hcount_ge β
              have h2 := hcount_ge p
              have heq_f : ((rowEndsList β L).filter (m' + 1 ≤ ·)).length =
                  ((rowEndsList p L).filter (m' + 1 ≤ ·)).length := by
                have hF_p := rowEndsList_count p q L hq hq' hL'
                have hperm : (rowEndsList β L).Perm (rowEndsList p L) :=
                  Multiset.coe_eq_coe.mp (hβ_F.trans hF_p.symm)
                exact (hperm.filter _).length_eq
              omega
            · have h0p : diagonalSequence p.parts (m' + 1) = 0 := hzero_ge (m' + 1) (by omega)
              have h0β : diagonalSequence β.parts (m' + 1) = 0 := by
                rw [diagonalSequence_succ_eq_card, card_eq_zero, filter_eq_empty_iff]
                intro x hx hmem
                have hxsum := Finset.mem_antidiagonal.mp hx
                have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
                have hle_L : (YoungDiagram.ofPartition β).rowLen x.1 + x.1 ≤ L := by
                  by_cases hx1 : x.1 < L + 1
                  · have hmem_re : (YoungDiagram.ofPartition β).rowLen x.1 + x.1 ∈
                        rowEndsList β L := by
                      rw [rowEndsList]; exact List.mem_map.mpr ⟨x.1, List.mem_range.mpr hx1, rfl⟩
                    have hmem_F : (YoungDiagram.ofPartition β).rowLen x.1 + x.1 ∈ F :=
                      hβ_F ▸ Multiset.mem_coe.mpr hmem_re
                    rw [Multiset.mem_sum] at hmem_F
                    obtain ⟨i, hi, hxi⟩ := hmem_F
                    rw [Multiset.eq_of_mem_replicate hxi]
                    exact (mem_Icc.mp hi).2
                  · rw [hβ_rowLen, List.getD_eq_default _ _ (by simp [r]; omega)] at hlt
                    omega
                omega
              rw [h0β, h0p]
        refine ⟨β, mem_coe.mpr (mem_filter.mpr ⟨mem_diagonalClass_iff.mpr hβ_diag,
          by simp [β, r]⟩), ?_⟩
        rw [hβ_rowEnds, List.take_left' hlen_u]
    rw [hbij, ncard_wordsEndGe k q L hqL hkL c (fun i hi => by
      simp only [c, (mem_Ico.mp hi).2, ↓reduceIte]; omega)]
    rw [min_eq_left hkL, max_eq_right hk.le]
    have hsplit_q : Ico q k = insert (k - 1) (Ico q (k - 1)) := by
      ext i; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit_q, prod_insert (by simp)]
    have hlast_fac : (c (k - 1) + c (k - 1 + 1) - 1).choose (c (k - 1)) =
        (b (k - 1) + b k).choose (b (k - 1) + 1) := by
      simp only [c, show k - 1 < k by omega, ↓reduceIte, show k - 1 + 1 = k by omega,
        lt_irrefl]
      congr 1; omega
    have hprod1 : ∏ i ∈ Ico q (k - 1), (c i + c (i + 1) - 1).choose (c i) =
        ∏ i ∈ Ico q (k - 1), (b i + b (i + 1) + 1).choose (b i + 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := (mem_Ico.mp hi).2
      simp only [c, show i < k by omega, show i + 1 < k by omega, ↓reduceIte]
      congr 1; omega
    have hprod2 : ∏ i ∈ Ico k L, (c i + c (i + 1)).choose (c i) =
        ∏ i ∈ Ico k L, (b i + b (i + 1)).choose (b i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := (mem_Ico.mp hi).1
      simp only [c, show ¬ i < k by omega, show ¬ i + 1 < k by omega, ↓reduceIte]
    rw [hlast_fac, hprod1, hprod2]
    simp only [b, show k - 1 + 1 = k by omega]

end

end MetaMathlibExt
