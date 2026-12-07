/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Perm

/-!
# The joint cherry–pitchfork recurrence and probability law

Proves Disanto and Wiehe's Proposition 3 (`jointPolynomial_succ`) and Proposition 4(ii)
(`randomJoining_joint_eq_coeff`) for unordered ranked binary tree shapes on `m + 1` leaves.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, §3.2, [arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3), pp. 14–15.
-/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
open Finset

namespace WantedExt.Biology.RankedTreePitchforksWanted

open scoped Pointwise

/-! ### Partition structure and laminarity of `partitionsOf h` -/

section Laminarity

private lemma part_mem_nonempty {n : ℕ} (h : RankedHistory n) :
    ∀ t < n, ∀ B ∈ (partitionsOf h).getD t ∅, B.Nonempty := by
  intro t
  induction t with
  | zero =>
    intro _ B hB
    rw [partitionsOf_getD_zero] at hB
    obtain ⟨a, -, rfl⟩ := mem_image.mp hB
    exact singleton_nonempty a
  | succ t ih =>
    intro ht B hB
    obtain ⟨X, hX, Y, hY, _, heq⟩ := partitionsOf_getD_succ h ht
    rw [heq, mem_insert] at hB
    rcases hB with rfl | hB
    · exact (ih (by omega) X hX).mono subset_union_left
    · exact ih (by omega) B (mem_of_mem_erase (mem_of_mem_erase hB))

private lemma part_pairwiseDisjoint_and_cover {n : ℕ} (h : RankedHistory n) :
    ∀ t < n, (∀ A ∈ (partitionsOf h).getD t ∅, ∀ B ∈ (partitionsOf h).getD t ∅,
        A ≠ B → Disjoint A B) ∧
      (∀ a : Fin n, ∃ B ∈ (partitionsOf h).getD t ∅, a ∈ B) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [partitionsOf_getD_zero]
    refine ⟨?_, ?_⟩
    · intro A hA B hB hne
      obtain ⟨a, -, rfl⟩ := mem_image.mp hA
      obtain ⟨b, -, rfl⟩ := mem_image.mp hB
      exact disjoint_singleton.mpr fun hab => hne (by rw [hab])
    · intro a
      exact ⟨{a}, mem_image_of_mem _ (mem_univ a), mem_singleton_self a⟩
  | succ t ih =>
    intro ht
    obtain ⟨hdisj, hcov⟩ := ih (by omega)
    obtain ⟨X, hX, Y, hY, hXY, heq⟩ := partitionsOf_getD_succ h ht
    rw [heq]
    refine ⟨?_, ?_⟩
    · intro A hA B hB hAB
      rw [mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact absurd rfl hAB
      · have hB' : B ∈ (partitionsOf h).getD t ∅ := mem_of_mem_erase (mem_of_mem_erase hB)
        have hBY : B ≠ Y := ne_of_mem_erase hB
        have hBX : B ≠ X := ne_of_mem_erase (mem_of_mem_erase hB)
        exact disjoint_union_left.mpr ⟨hdisj X hX B hB' hBX.symm, hdisj Y hY B hB' hBY.symm⟩
      · have hA' : A ∈ (partitionsOf h).getD t ∅ := mem_of_mem_erase (mem_of_mem_erase hA)
        have hAY : A ≠ Y := ne_of_mem_erase hA
        have hAX : A ≠ X := ne_of_mem_erase (mem_of_mem_erase hA)
        exact disjoint_union_right.mpr ⟨hdisj A hA' X hX hAX, hdisj A hA' Y hY hAY⟩
      · exact hdisj A (mem_of_mem_erase (mem_of_mem_erase hA))
          B (mem_of_mem_erase (mem_of_mem_erase hB)) hAB
    · intro a
      obtain ⟨B, hB, haB⟩ := hcov a
      by_cases hBX : B = X
      · exact ⟨X ∪ Y, mem_insert_self _ _, mem_union_left Y (hBX ▸ haB)⟩
      · by_cases hBY : B = Y
        · exact ⟨X ∪ Y, mem_insert_self _ _, mem_union_right X (hBY ▸ haB)⟩
        · exact ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨hBY, mem_erase.mpr ⟨hBX, hB⟩⟩), haB⟩

private lemma part_coarsen {n : ℕ} (h : RankedHistory n) :
    ∀ s t, s ≤ t → t < n → ∀ A ∈ (partitionsOf h).getD s ∅,
      ∃ B ∈ (partitionsOf h).getD t ∅, A ⊆ B := by
  intro s t hst
  induction t with
  | zero =>
    intro _ A hA
    obtain rfl : s = 0 := by omega
    exact ⟨A, hA, Subset.rfl⟩
  | succ t ih =>
    intro ht A hA
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact ⟨A, hA, Subset.rfl⟩
    · obtain ⟨B, hB, hAB⟩ := ih (by omega) (by omega) A hA
      obtain ⟨X, hX, Y, hY, _, heq⟩ := partitionsOf_getD_succ h ht
      rw [heq]
      by_cases hBX : B = X
      · exact ⟨X ∪ Y, mem_insert_self _ _, hAB.trans (hBX ▸ subset_union_left)⟩
      · by_cases hBY : B = Y
        · exact ⟨X ∪ Y, mem_insert_self _ _, hAB.trans (hBY ▸ subset_union_right)⟩
        · exact ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨hBY, mem_erase.mpr ⟨hBX, hB⟩⟩), hAB⟩

private lemma mem_blockUnion_iff {n : ℕ} (h : RankedHistory n) (B : Finset (Fin n)) :
    B ∈ blockUnion (partitionsOf h) ↔ ∃ t < n, B ∈ (partitionsOf h).getD t ∅ := by
  simp only [blockUnion, mem_biUnion, List.mem_toFinset, id]
  constructor
  · rintro ⟨Q, hQ, hB⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hQ
    have htn : t < n := by rwa [length_partitionsOf] at ht
    refine ⟨t, htn, ?_⟩
    rwa [List.getD_eq_getElem _ _ ht]
  · rintro ⟨t, htn, hB⟩
    have ht : t < (partitionsOf h).length := by rwa [length_partitionsOf]
    rw [List.getD_eq_getElem _ _ ht] at hB
    exact ⟨(partitionsOf h)[t], List.getElem_mem ht, hB⟩

private lemma blockUnion_laminar {n : ℕ} (h : RankedHistory n) {A B : Finset (Fin n)}
    (hA : A ∈ blockUnion (partitionsOf h)) (hB : B ∈ blockUnion (partitionsOf h)) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  obtain ⟨s, hs, hAs⟩ := (mem_blockUnion_iff h A).mp hA
  obtain ⟨t, ht, hBt⟩ := (mem_blockUnion_iff h B).mp hB
  rcases le_total s t with hst | hts
  · obtain ⟨B', hB', hAB'⟩ := part_coarsen h s t hst ht A hAs
    by_cases heq : B' = B
    · exact Or.inr (Or.inl (heq ▸ hAB'))
    · exact Or.inl (Disjoint.mono_left hAB'
        ((part_pairwiseDisjoint_and_cover h t ht).1 B' hB' B hBt heq))
  · obtain ⟨A', hA', hBA'⟩ := part_coarsen h t s hts hs B hBt
    by_cases heq : A' = A
    · exact Or.inr (Or.inr (heq ▸ hBA'))
    · exact Or.inl (Disjoint.mono_right hBA'
        ((part_pairwiseDisjoint_and_cover h s hs).1 A hAs A' hA' (Ne.symm heq)))

private lemma blockUnion_eq_of_card_eq {n : ℕ} (h : RankedHistory n) {A B : Finset (Fin n)}
    (hA : A ∈ blockUnion (partitionsOf h)) (hB : B ∈ blockUnion (partitionsOf h))
    {a : Fin n} (haA : a ∈ A) (haB : a ∈ B) (hcard : A.card = B.card) : A = B := by
  rcases blockUnion_laminar h hA hB with hdisj | hsub | hsub
  · exact absurd haB (disjoint_left.mp hdisj haA)
  · exact eq_of_subset_of_card_le hsub hcard.ge
  · exact (eq_of_subset_of_card_le hsub hcard.le).symm

private lemma blocksOfCard_pairwiseDisjoint {n k : ℕ} (h : RankedHistory n)
    {A B : Finset (Fin n)} (hA : A ∈ blocksOfCard k (partitionsOf h))
    (hB : B ∈ blocksOfCard k (partitionsOf h)) (hne : A ≠ B) : Disjoint A B := by
  rw [blocksOfCard, mem_filter] at hA hB
  rw [disjoint_left]
  intro a haA haB
  exact hne (blockUnion_eq_of_card_eq h hA.1 hB.1 haA haB (hA.2.trans hB.2.symm))

private lemma exists_creation_step {n : ℕ} (h : RankedHistory n) {B : Finset (Fin n)}
    (hB : B ∈ blockUnion (partitionsOf h)) (hcard : 2 ≤ B.card) :
    ∃ t, t + 1 < n ∧ B ∉ (partitionsOf h).getD t ∅ ∧ B ∈ (partitionsOf h).getD (t + 1) ∅ ∧
      ∃ X ∈ (partitionsOf h).getD t ∅, ∃ Y ∈ (partitionsOf h).getD t ∅,
        X ≠ Y ∧ Disjoint X Y ∧ B = X ∪ Y ∧
        (partitionsOf h).getD (t + 1) ∅ =
          insert B ((((partitionsOf h).getD t ∅).erase X).erase Y) := by
  classical
  have hex : ∃ k, k < n ∧ B ∈ (partitionsOf h).getD k ∅ := (mem_blockUnion_iff h B).mp hB
  let k := Nat.find hex
  have hk : k < n ∧ B ∈ (partitionsOf h).getD k ∅ := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    have hB0 : B ∈ (partitionsOf h).getD 0 ∅ := h0 ▸ hk.2
    rw [partitionsOf_getD_zero] at hB0
    obtain ⟨a, -, rfl⟩ := mem_image.mp hB0
    simp at hcard
  obtain ⟨t, hkt⟩ : ∃ t, k = t + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  rw [hkt] at hk
  have hnot : B ∉ (partitionsOf h).getD t ∅ := fun hBt =>
    Nat.find_min hex (show t < k by omega) ⟨by omega, hBt⟩
  obtain ⟨X, hX, Y, hY, hXY, heq⟩ := partitionsOf_getD_succ h hk.1
  have hBXY : B = X ∪ Y := by
    have hmem := hk.2
    rw [heq, mem_insert] at hmem
    rcases hmem with rfl | hmem
    · rfl
    · exact absurd (mem_of_mem_erase (mem_of_mem_erase hmem)) hnot
  refine ⟨t, hk.1, hnot, hk.2, X, hX, Y, hY, hXY,
    (part_pairwiseDisjoint_and_cover h t (by omega)).1 X hX Y hY hXY, hBXY, ?_⟩
  rwa [hBXY]

private lemma pitchfork_decomp {n : ℕ} (h : RankedHistory n) {P : Finset (Fin n)}
    (hP : P ∈ blocksOfCard 3 (partitionsOf h)) :
    ∃ C ∈ blocksOfCard 2 (partitionsOf h), ∃ z : Fin n,
      C ⊆ P ∧ z ∈ P ∧ z ∉ C ∧ P = insert z C ∧
      (∀ C' ∈ blocksOfCard 2 (partitionsOf h), C' ⊆ P → C' = C) ∧
      (∀ z' ∈ P, (∀ C' ∈ blocksOfCard 2 (partitionsOf h), z' ∉ C') → z' = z) := by
  rw [blocksOfCard, mem_filter] at hP
  obtain ⟨t, ht, _, _, X, hX, Y, hY, hXY, hdisj, hPXY, _⟩ :=
    exists_creation_step h hP.1 (by omega)
  have hXpos : 1 ≤ X.card := (part_mem_nonempty h t (by omega) X hX).card_pos
  have hYpos : 1 ≤ Y.card := (part_mem_nonempty h t (by omega) Y hY).card_pos
  have hsum : X.card + Y.card = 3 := by
    rw [← card_union_of_disjoint hdisj, ← hPXY, hP.2]
  have hXU : X ∈ blockUnion (partitionsOf h) := (mem_blockUnion_iff h X).mpr ⟨t, by omega, hX⟩
  have hYU : Y ∈ blockUnion (partitionsOf h) := (mem_blockUnion_iff h Y).mpr ⟨t, by omega, hY⟩
  have hbuild : ∀ (C S : Finset (Fin n)), C ∈ blockUnion (partitionsOf h) →
      C.card = 2 → S.card = 1 → Disjoint C S → P = C ∪ S →
      ∃ C' ∈ blocksOfCard 2 (partitionsOf h), ∃ z : Fin n,
        C' ⊆ P ∧ z ∈ P ∧ z ∉ C' ∧ P = insert z C' ∧
        (∀ C'' ∈ blocksOfCard 2 (partitionsOf h), C'' ⊆ P → C'' = C') ∧
        (∀ z' ∈ P, (∀ C'' ∈ blocksOfCard 2 (partitionsOf h), z' ∉ C'') → z' = z) := by
    intro C S hCU hC2 hS1 hCS hPCS
    obtain ⟨z, rfl⟩ := card_eq_one.mp hS1
    have hCmem : C ∈ blocksOfCard 2 (partitionsOf h) := by
      rw [blocksOfCard, mem_filter]; exact ⟨hCU, hC2⟩
    have hzC : z ∉ C := fun hz => disjoint_left.mp hCS hz (mem_singleton_self z)
    have hPins : P = insert z C := by rw [hPCS, union_comm, singleton_union]
    refine ⟨C, hCmem, z, hPCS ▸ subset_union_left, hPins ▸ mem_insert_self z C, hzC, hPins, ?_, ?_⟩
    · intro C'' hC'' hsub
      by_contra hne
      have hd := blocksOfCard_pairwiseDisjoint h hC'' hCmem hne
      have hle := card_le_card (union_subset hsub (hPCS ▸ subset_union_left))
      rw [card_union_of_disjoint hd, (mem_filter.mp hC'').2, hC2, hP.2] at hle
      omega
    · intro z' hz' hno
      rw [hPins, mem_insert] at hz'
      rcases hz' with rfl | hz'
      · rfl
      · exact absurd hz' (hno C hCmem)
  by_cases hX2 : X.card = 2
  · exact hbuild X Y hXU hX2 (by omega) hdisj hPXY
  · exact hbuild Y X hYU (by omega) (by omega) hdisj.symm (by rw [hPXY, union_comm])

private lemma singleton_mem_iff_of_cherry {n : ℕ} (h : RankedHistory n)
    {C : Finset (Fin n)} (hC : C ∈ blocksOfCard 2 (partitionsOf h))
    {a b : Fin n} (_hab : a ≠ b) (hCab : C = {a, b}) :
    ∀ t < n, {a} ∈ (partitionsOf h).getD t ∅ ↔ {b} ∈ (partitionsOf h).getD t ∅ := by
  have hCU : C ∈ blockUnion (partitionsOf h) := (mem_filter.mp hC).1
  have hC2 : C.card = 2 := (mem_filter.mp hC).2
  obtain ⟨s, hs, _, hCs1, X, hX, Y, hY, hXY, hdisj, hCXY, _⟩ :=
    exists_creation_step h hCU (by omega)
  have hXpos : 1 ≤ X.card := (part_mem_nonempty h s (by omega) X hX).card_pos
  have hYpos : 1 ≤ Y.card := (part_mem_nonempty h s (by omega) Y hY).card_pos
  have hsum : X.card + Y.card = 2 := by
    rw [← card_union_of_disjoint hdisj, ← hCXY, hC2]
  obtain ⟨x, rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
  obtain ⟨y, rfl⟩ := card_eq_one.mp (show Y.card = 1 by omega)
  have hpair : ({a, b} : Finset (Fin n)) = {x, y} := by rw [← hCab, hCXY]; rfl
  have ha_mem : {a} ∈ (partitionsOf h).getD s ∅ := by
    have : a ∈ ({x, y} : Finset (Fin n)) := hpair ▸ mem_insert_self a {b}
    rw [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hb_mem : {b} ∈ (partitionsOf h).getD s ∅ := by
    have : b ∈ ({x, y} : Finset (Fin n)) := hpair ▸ mem_insert_of_mem (mem_singleton_self b)
    rw [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  intro t ht
  rcases le_or_gt t s with hts | hst
  · have hsing : ∀ u : Fin n, {u} ∈ (partitionsOf h).getD s ∅ →
        {u} ∈ (partitionsOf h).getD t ∅ := by
      intro u hu
      obtain ⟨B, hB, huB⟩ := (part_pairwiseDisjoint_and_cover h t ht).2 u
      obtain ⟨B', hB', hBB'⟩ := part_coarsen h t s hts (by omega) B hB
      have hB'eq : B' = {u} := by
        by_contra hne
        exact disjoint_left.mp ((part_pairwiseDisjoint_and_cover h s (by omega)).1 B' hB' {u} hu
          hne) (hBB' huB) (mem_singleton_self u)
      have hBeq : B = {u} := subset_antisymm (hB'eq ▸ hBB') (singleton_subset_iff.mpr huB)
      exact hBeq ▸ hB
    exact iff_of_true (hsing a ha_mem) (hsing b hb_mem)
  · have hnot : ∀ u ∈ C, {u} ∉ (partitionsOf h).getD t ∅ := by
      intro u hu hmem
      obtain ⟨B, hB, hCB⟩ := part_coarsen h (s + 1) t (by omega) ht C hCs1
      have hBeq : B = {u} := by
        by_contra hne
        exact disjoint_left.mp ((part_pairwiseDisjoint_and_cover h t ht).1 B hB {u} hmem hne)
          (hCB hu) (mem_singleton_self u)
      have hle : C.card ≤ ({u} : Finset (Fin n)).card := card_le_card (hBeq ▸ hCB)
      rw [hC2, card_singleton] at hle
      omega
    exact iff_of_false (hnot a (hCab ▸ mem_insert_self a {b}))
      (hnot b (hCab ▸ mem_insert_of_mem (mem_singleton_self b)))

end Laminarity

/-! ### Part 1: Proof of the joint cherry–pitchfork recurrence (`jointPolynomial_succ`) -/

section Recurrence

private lemma liftCount_two_eq {m : ℕ} (t : RankedHistory (m + 1)) (a : Fin (m + 1)) :
    liftCount 2 t a.val = t.cherries +
      if ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C then 0 else 1 := by
  classical
  let U := blockUnion (partitionsOf t)
  let C2 := blocksOfCard 2 (partitionsOf t)
  have hsing : {a} ∈ U := by
    rw [mem_blockUnion_iff]
    refine ⟨0, Nat.succ_pos m, ?_⟩
    rw [partitionsOf_getD_zero]
    exact mem_image_of_mem _ (mem_univ a)
  have hsplit : (U.filter fun B => B.card + (if ∃ j ∈ B, j.val = a.val then 1 else 0) = 2) =
      insert {a} (C2.filter fun B => a ∉ B) := by
    ext B
    simp only [mem_filter, mem_insert, C2, blocksOfCard]
    have hex : (∃ j ∈ B, j.val = a.val) ↔ a ∈ B :=
      ⟨fun ⟨j, hj, hja⟩ => by rwa [show a = j from Fin.ext hja.symm], fun ha => ⟨a, ha, rfl⟩⟩
    simp only [hex]
    constructor
    · rintro ⟨hBU, hcard⟩
      by_cases haB : a ∈ B
      · simp only [haB, ↓reduceIte] at hcard
        obtain ⟨b, rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
        rw [mem_singleton] at haB
        exact Or.inl (by rw [haB])
      · simp only [haB, ↓reduceIte, add_zero] at hcard
        exact Or.inr ⟨⟨hBU, hcard⟩, haB⟩
    · rintro (rfl | ⟨⟨hBU, hcard⟩, haB⟩)
      · exact ⟨hsing, by simp⟩
      · exact ⟨hBU, by simp [haB, hcard]⟩
  have hnotmem : {a} ∉ C2.filter (fun B => a ∉ B) := by
    simp only [mem_filter, mem_singleton, not_true_eq_false, and_false, not_false_eq_true]
  change (U.filter fun B => B.card + (if ∃ j ∈ B, j.val = a.val then 1 else 0) = 2).card = _
  rw [hsplit, card_insert_of_notMem hnotmem]
  have hpart := card_filter_add_card_filter_not (s := C2) (fun B => a ∈ B)
  have hch : C2.card = t.cherries := rfl
  by_cases h : ∃ C ∈ C2, a ∈ C
  · obtain ⟨C, hC, haC⟩ := h
    have hone : (C2.filter fun B => a ∈ B) = {C} := by
      ext B
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hB, haB⟩
        by_contra hne
        exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hB hC hne) haB haC
      · rintro rfl; exact ⟨hC, haC⟩
    rw [hone, card_singleton, hch] at hpart
    have : ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := ⟨C, hC, haC⟩
    simp only [this, ↓reduceIte, add_zero]
    omega
  · have hzero : (C2.filter fun B => a ∈ B) = ∅ := by
      rw [filter_eq_empty_iff]
      intro B hB haB
      exact h ⟨B, hB, haB⟩
    rw [hzero, card_empty, zero_add, hch] at hpart
    have : ¬ ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := h
    simp only [this, ↓reduceIte]
    omega

private lemma liftCount_three_eq {m : ℕ} (t : RankedHistory (m + 1)) (a : Fin (m + 1)) :
    liftCount 3 t a.val = t.pitchforks +
      (if ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C then 1 else 0) -
      (if ∃ P ∈ blocksOfCard 3 (partitionsOf t), a ∈ P then 1 else 0) := by
  classical
  let U := blockUnion (partitionsOf t)
  let C2 := blocksOfCard 2 (partitionsOf t)
  let C3 := blocksOfCard 3 (partitionsOf t)
  have hsplit : (U.filter fun B => B.card + (if ∃ j ∈ B, j.val = a.val then 1 else 0) = 3) =
      (C2.filter fun B => a ∈ B) ∪ (C3.filter fun B => a ∉ B) := by
    ext B
    simp only [mem_filter, mem_union, C2, C3, blocksOfCard]
    have hex : (∃ j ∈ B, j.val = a.val) ↔ a ∈ B :=
      ⟨fun ⟨j, hj, hja⟩ => by rwa [show a = j from Fin.ext hja.symm], fun ha => ⟨a, ha, rfl⟩⟩
    simp only [hex]
    constructor
    · rintro ⟨hBU, hcard⟩
      by_cases haB : a ∈ B
      · simp only [haB, ↓reduceIte] at hcard
        exact Or.inl ⟨⟨hBU, by omega⟩, haB⟩
      · simp only [haB, ↓reduceIte, add_zero] at hcard
        exact Or.inr ⟨⟨hBU, hcard⟩, haB⟩
    · rintro (⟨⟨hBU, hcard⟩, haB⟩ | ⟨⟨hBU, hcard⟩, haB⟩)
      · exact ⟨hBU, by simp [haB, hcard]⟩
      · exact ⟨hBU, by simp [haB, hcard]⟩
  have hdisj : Disjoint (C2.filter fun B => a ∈ B) (C3.filter fun B => a ∉ B) := by
    rw [disjoint_left]
    intro B h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  change (U.filter fun B => B.card + (if ∃ j ∈ B, j.val = a.val then 1 else 0) = 3).card = _
  rw [hsplit, card_union_of_disjoint hdisj]
  have hc2 : (C2.filter fun B => a ∈ B).card =
      if ∃ C ∈ C2, a ∈ C then 1 else 0 := by
    by_cases h : ∃ C ∈ C2, a ∈ C
    · obtain ⟨C, hC, haC⟩ := h
      have hone : (C2.filter fun B => a ∈ B) = {C} := by
        ext B; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hB, haB⟩
          by_contra hne
          exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hB hC hne) haB haC
        · rintro rfl; exact ⟨hC, haC⟩
      rw [hone, card_singleton, ite_eq_left ⟨C, hC, haC⟩]
    · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
      intro B hB haB; exact h ⟨B, hB, haB⟩
  have hc3 : (C3.filter fun B => a ∉ B).card =
      t.pitchforks - (if ∃ P ∈ C3, a ∈ P then 1 else 0) := by
    have hpart := card_filter_add_card_filter_not (s := C3) (fun B => a ∈ B)
    have hpf : C3.card = t.pitchforks := rfl
    by_cases h : ∃ P ∈ C3, a ∈ P
    · obtain ⟨P, hP, haP⟩ := h
      have hone : (C3.filter fun B => a ∈ B) = {P} := by
        ext B; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hB, haB⟩
          by_contra hne
          exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hB hP hne) haB haP
        · rintro rfl; exact ⟨hP, haP⟩
      rw [hone, card_singleton, hpf] at hpart
      rw [ite_eq_left ⟨P, hP, haP⟩]
      omega
    · have hzero : (C3.filter fun B => a ∈ B) = ∅ := by
        rw [filter_eq_empty_iff]; intro B hB haB; exact h ⟨B, hB, haB⟩
      rw [hzero, card_empty, zero_add, hpf] at hpart
      rw [ite_eq_right h]
      omega
  have hle3 : (if ∃ P ∈ C3, a ∈ P then 1 else 0) ≤ t.pitchforks := by
    split_ifs with h
    · obtain ⟨P, hP, _⟩ := h
      exact Finset.card_pos.mpr ⟨P, hP⟩
    · exact Nat.zero_le _
  dsimp only [C2, C3] at hc2 hc3 hle3
  rw [hc2, hc3]
  omega

private lemma leafDepth_eq_iff_cherry {m : ℕ} (hm : 0 < m) (t : RankedHistory (m + 1))
    {a b : Fin (m + 1)} (hab : a ≠ b) :
    leafDepth (stepPairs t) a.val = leafDepth (stepPairs t) b.val ↔
      {a, b} ∈ blocksOfCard 2 (partitionsOf t) := by
  have hvs := validSteps_stepPairs (by omega : 0 < m + 1) t
  have hspec (u : Fin (m + 1)) (k : ℕ) (hk : k < m + 1) :
      {u} ∈ (partitionsOf t).getD k ∅ ↔ k < leafDepth (stepPairs t) u.val := by
    rw [partitionsOf_eq]
    exact leafDepth_spec (stepPairs t) (m + 1) hvs u.val u.2 k hk
  have hpos (u : Fin (m + 1)) : 0 < leafDepth (stepPairs t) u.val := leafDepth_pos _ _
  have hle (u : Fin (m + 1)) : leafDepth (stepPairs t) u.val ≤ m := by
    have := leafDepth_le (stepPairs t) (m + 1) hvs (by omega) u.val u.2
    omega
  constructor
  · intro heq
    set d := leafDepth (stepPairs t) a.val
    have hd1 : 1 ≤ d := hpos a
    have hdm : d ≤ m := hle a
    have ha_in : {a} ∈ (partitionsOf t).getD (d - 1) ∅ :=
      (hspec a (d - 1) (by omega)).mpr (by omega)
    have ha_out : {a} ∉ (partitionsOf t).getD d ∅ := by
      rw [hspec a d (by omega)]; omega
    have hb_in : {b} ∈ (partitionsOf t).getD (d - 1) ∅ :=
      (hspec b (d - 1) (by omega)).mpr (by omega)
    have hb_out : {b} ∉ (partitionsOf t).getD d ∅ := by
      rw [hspec b d (by omega)]; omega
    obtain ⟨X, hX, Y, hY, hXY, hstep⟩ :=
      partitionsOf_getD_succ t (show d - 1 + 1 < m + 1 by omega)
    rw [show d - 1 + 1 = d by omega] at hstep
    have ha_xy : {a} = X ∨ {a} = Y := by
      by_contra hnot
      push Not at hnot
      exact ha_out (hstep ▸
        mem_insert_of_mem (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, ha_in⟩⟩))
    have hb_xy : {b} = X ∨ {b} = Y := by
      by_contra hnot
      push Not at hnot
      exact hb_out (hstep ▸
        mem_insert_of_mem (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hb_in⟩⟩))
    have hpair : X ∪ Y = {a, b} := by
      rcases ha_xy with h1 | h1 <;> rcases hb_xy with h2 | h2
      · exact absurd (singleton_inj.mp (h1.trans h2.symm)) hab
      · rw [← h1, ← h2]; rfl
      · rw [← h1, ← h2, union_comm]; rfl
      · exact absurd (singleton_inj.mp (h1.trans h2.symm)) hab
    rw [blocksOfCard, mem_filter]
    refine ⟨(mem_blockUnion_iff t {a, b}).mpr ⟨d, by omega, ?_⟩, card_pair hab⟩
    rw [hstep, hpair]
    exact mem_insert_self _ _
  · intro hC
    have hiff := singleton_mem_iff_of_cherry t hC hab rfl
    have ha_le := hle a
    have hb_le := hle b
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : {b} ∈ (partitionsOf t).getD (leafDepth (stepPairs t) a.val) ∅ :=
        (hspec b _ (by omega)).mpr hlt
      have h2 := (hiff _ (by omega)).mpr h1
      have h3 := (hspec a _ (by omega)).mp h2
      omega
    · have h1 : {a} ∈ (partitionsOf t).getD (leafDepth (stepPairs t) b.val) ∅ :=
        (hspec a _ (by omega)).mpr hlt
      have h2 := (hiff _ (by omega)).mp h1
      have h3 := (hspec b _ (by omega)).mp h2
      omega

private lemma pderiv_monomial_markDegrees (c r : ℕ) :
    let M : MvPolynomial Bool ℚ := MvPolynomial.monomial (markDegrees c r) 1
    MvPolynomial.pderiv false M =
        (c : ℚ) • MvPolynomial.monomial (markDegrees (c - 1) r) 1 ∧
      MvPolynomial.pderiv true M =
        (r : ℚ) • MvPolynomial.monomial (markDegrees c (r - 1)) 1 := by
  dsimp only
  constructor
  · rw [MvPolynomial.pderiv_monomial]
    have hf : markDegrees c r false = c := by simp [markDegrees]
    rw [hf]
    rcases c with _ | c
    · simp
    · have hsub : markDegrees (c + 1) r - Finsupp.single false 1 = markDegrees c r := by
        ext b; cases b <;> simp [markDegrees]
      rw [hsub, Nat.add_sub_cancel]
      simp [MvPolynomial.smul_monomial]
  · rw [MvPolynomial.pderiv_monomial]
    have ht : markDegrees c r true = r := by simp [markDegrees]
    rw [ht]
    rcases r with _ | r
    · simp
    · have hsub : markDegrees c (r + 1) - Finsupp.single true 1 = markDegrees c r := by
        ext b; cases b <;> simp [markDegrees]
      rw [hsub, Nat.add_sub_cancel]
      simp [MvPolynomial.smul_monomial]

private lemma mul_X_monomial_markDegrees (c r : ℕ) :
    MvPolynomial.X false * MvPolynomial.monomial (markDegrees c r) (1 : ℚ) =
        MvPolynomial.monomial (markDegrees (c + 1) r) 1 ∧
      MvPolynomial.X true * MvPolynomial.monomial (markDegrees c r) (1 : ℚ) =
        MvPolynomial.monomial (markDegrees c (r + 1)) 1 := by
  constructor
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
    ext b; cases b <;> simp [markDegrees, add_comm]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
    ext b; cases b <;> simp [markDegrees, add_comm]

private lemma single_shape_step_poly {m : ℕ} (hm : 0 < m) (t : RankedHistory (m + 1)) :
    let x : MvPolynomial Bool ℚ := MvPolynomial.X false
    let v : MvPolynomial Bool ℚ := MvPolynomial.X true
    let M : MvPolynomial Bool ℚ := MvPolynomial.monomial (markDegrees t.cherries t.pitchforks) 1
    (∑ d ∈ (univ : Finset (Fin (m + 1))).image (fun a => leafDepth (stepPairs t) a.val),
        if h : ∃ a : Fin (m + 1), leafDepth (stepPairs t) a.val = d then
          MvPolynomial.monomial (markDegrees (liftCount 2 t (Classical.choose h).val)
            (liftCount 3 t (Classical.choose h).val)) (1 : ℚ)
        else 0) =
      (v + x) * (1 - v) * MvPolynomial.pderiv true M +
        (m + 1 : ℕ) • (x * M) + x * (v - 2 * x) * MvPolynomial.pderiv false M := by
  classical
  set c := t.cherries
  set r := t.pitchforks
  let C2 := blocksOfCard 2 (partitionsOf t)
  let C3 := blocksOfCard 3 (partitionsOf t)
  let depth (a : Fin (m + 1)) : ℕ := leafDepth (stepPairs t) a.val
  let inC2 (a : Fin (m + 1)) : Prop := ∃ C ∈ C2, a ∈ C
  let inC3 (a : Fin (m + 1)) : Prop := ∃ P ∈ C3, a ∈ P
  -- Partition `univ : Finset (Fin (m + 1))` into the 4 classes
  let A1 := univ.filter fun a => inC2 a ∧ inC3 a
  let A2 := univ.filter fun a => inC2 a ∧ ¬ inC3 a
  let A3 := univ.filter fun a => ¬ inC2 a ∧ inC3 a
  let A4 := univ.filter fun a => ¬ inC2 a ∧ ¬ inC3 a
  let D1 := A1.image depth
  let D2 := A2.image depth
  let D3 := A3.image depth
  let D4 := A4.image depth
  -- Helper: if two leaves have the same depth, they belong to the same class
  have hsame_class : ∀ a b : Fin (m + 1), depth a = depth b →
      (inC2 a ↔ inC2 b) ∧ (inC3 a ↔ inC3 b) := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; exact ⟨Iff.rfl, Iff.rfl⟩
    · have hC : ({a, b} : Finset (Fin (m + 1))) ∈ C2 := (leafDepth_eq_iff_cherry hm t heq).mp hab
      have hCU : ({a, b} : Finset (Fin (m + 1))) ∈ blockUnion (partitionsOf t) :=
        (mem_filter.mp hC).1
      refine ⟨iff_of_true ⟨_, hC, mem_insert_self _ _⟩
        ⟨_, hC, mem_insert_of_mem (mem_singleton_self _)⟩, ?_⟩
      constructor
      · rintro ⟨P, hP, haP⟩
        have hPU : P ∈ blockUnion (partitionsOf t) := (mem_filter.mp hP).1
        have hP3 : P.card = 3 := (mem_filter.mp hP).2
        rcases blockUnion_laminar t hCU hPU with hd | hsub | hsub
        · exact absurd haP (disjoint_left.mp hd (mem_insert_self _ _))
        · exact ⟨P, hP, hsub (mem_insert_of_mem (mem_singleton_self _))⟩
        · have := card_le_card hsub; rw [hP3, card_pair heq] at this; omega
      · rintro ⟨P, hP, hbP⟩
        have hPU : P ∈ blockUnion (partitionsOf t) := (mem_filter.mp hP).1
        have hP3 : P.card = 3 := (mem_filter.mp hP).2
        rcases blockUnion_laminar t hCU hPU with hd | hsub | hsub
        · exact absurd hbP (disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)))
        · exact ⟨P, hP, hsub (mem_insert_self _ _)⟩
        · have := card_le_card hsub; rw [hP3, card_pair heq] at this; omega
  -- Pairwise disjointness of D1, D2, D3, D4
  have hD_disj : ∀ (S T : Finset (Fin (m + 1))),
      (∀ a ∈ S, ∀ b ∈ T, ¬ ((inC2 a ↔ inC2 b) ∧ (inC3 a ↔ inC3 b))) →
      Disjoint (S.image depth) (T.image depth) := by
    intro S T hST
    rw [disjoint_left]
    intro d hd1 hd2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd1
    obtain ⟨b, hb, hab⟩ := mem_image.mp hd2
    exact hST a ha b hb (hsame_class a b hab.symm)
  have h12 : Disjoint D1 D2 := hD_disj A1 A2 fun a ha b hb ⟨_, h3⟩ => by
    simp only [A1, A2, mem_filter, mem_univ, true_and] at ha hb; exact hb.2 (h3.mp ha.2)
  have h13 : Disjoint D1 D3 := hD_disj A1 A3 fun a ha b hb ⟨h2, _⟩ => by
    simp only [A1, A3, mem_filter, mem_univ, true_and] at ha hb; exact hb.1 (h2.mp ha.1)
  have h14 : Disjoint D1 D4 := hD_disj A1 A4 fun a ha b hb ⟨h2, _⟩ => by
    simp only [A1, A4, mem_filter, mem_univ, true_and] at ha hb; exact hb.1 (h2.mp ha.1)
  have h23 : Disjoint D2 D3 := hD_disj A2 A3 fun a ha b hb ⟨h2, _⟩ => by
    simp only [A2, A3, mem_filter, mem_univ, true_and] at ha hb; exact hb.1 (h2.mp ha.1)
  have h24 : Disjoint D2 D4 := hD_disj A2 A4 fun a ha b hb ⟨h2, _⟩ => by
    simp only [A2, A4, mem_filter, mem_univ, true_and] at ha hb; exact hb.1 (h2.mp ha.1)
  have h34 : Disjoint D3 D4 := hD_disj A3 A4 fun a ha b hb ⟨_, h3⟩ => by
    simp only [A3, A4, mem_filter, mem_univ, true_and] at ha hb; exact hb.2 (h3.mp ha.2)
  -- Union of D1, D2, D3, D4 is the full image
  have hunion : (univ : Finset (Fin (m + 1))).image depth = D1 ∪ D2 ∪ D3 ∪ D4 := by
    have hu : (univ : Finset (Fin (m + 1))) = A1 ∪ A2 ∪ A3 ∪ A4 := by
      ext a
      simp only [A1, A2, A3, A4, mem_union, mem_filter, mem_univ, true_and]
      by_cases h2 : inC2 a <;> by_cases h3 : inC3 a <;> simp [h2, h3]
    rw [hu, image_union, image_union, image_union]
  -- Cardinalities of D1, D2, D3, D4 and bounds r ≤ c, 2c + r ≤ m + 1
  -- Depth on cherries: each C ∈ C2 has a unique depth shared by its 2 elements
  have hC2_depth : ∀ C ∈ C2, ∃ d, ∀ a ∈ C, depth a = d := by
    intro C hC
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hC).2
    refine ⟨depth a, fun u hu => ?_⟩
    rw [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact ((leafDepth_eq_iff_cherry hm t hab).mpr hC).symm
  -- Distinct cherries have distinct depths
  have hC2_depth_inj : ∀ C1 ∈ C2, ∀ C2' ∈ C2, ∀ a ∈ C1, ∀ b ∈ C2',
      depth a = depth b → C1 = C2' := by
    intro C1 hC1 C2' hC2' a ha b hb hd
    by_cases hab : a = b
    · subst hab
      by_contra hne
      exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hC1 hC2' hne) ha hb
    · have hpair : ({a, b} : Finset (Fin (m + 1))) ∈ C2 :=
        (leafDepth_eq_iff_cherry hm t hab).mp hd
      have h1 : C1 = {a, b} := by
        by_contra hne
        exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hC1 hpair hne) ha
          (mem_insert_self _ _)
      have h2 : C2' = {a, b} := by
        by_contra hne
        exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hC2' hpair hne) hb
          (mem_insert_of_mem (mem_singleton_self _))
      exact h1.trans h2.symm
  -- Cherry inside a pitchfork
  let C2_in := C2.filter fun C => ∃ P ∈ C3, C ⊆ P
  let C2_out := C2.filter fun C => ¬ ∃ P ∈ C3, C ⊆ P
  have hC2_in_card : C2_in.card = r := by
    symm
    refine card_bij (fun P hP => Classical.choose (pitchfork_decomp t hP)) ?_ ?_ ?_
    · intro P hP
      have hspec := Classical.choose_spec (pitchfork_decomp t hP)
      obtain ⟨hC, z, hsub, _⟩ := hspec
      exact mem_filter.mpr ⟨hC, P, hP, hsub⟩
    · intro P1 hP1 P2 hP2 heq
      obtain ⟨hC1, _, hsub1, _⟩ := Classical.choose_spec (pitchfork_decomp t hP1)
      obtain ⟨_, _, hsub2, _⟩ := Classical.choose_spec (pitchfork_decomp t hP2)
      obtain ⟨a, ha⟩ := (card_pos.mp (by rw [(mem_filter.mp hC1).2]; omega))
      by_contra hne
      exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hP1 hP2 hne)
        (hsub1 ha) (hsub2 (heq ▸ ha))
    · intro C hC
      rw [mem_filter] at hC
      obtain ⟨P, hP, hsub⟩ := hC.2
      refine ⟨P, hP, ?_⟩
      obtain ⟨_, _, _, _, _, _, huniq, _⟩ := Classical.choose_spec (pitchfork_decomp t hP)
      exact (huniq C hC.1 hsub).symm
  have hr_le_c : r ≤ c := by
    rw [← hC2_in_card]; exact card_le_card (filter_subset _ _)
  have hC2_out_card : C2_out.card = c - r := by
    have hsum := card_filter_add_card_filter_not (s := C2) (fun C => ∃ P ∈ C3, C ⊆ P)
    change C2_in.card + C2_out.card = C2.card at hsum
    have hc : C2.card = c := rfl
    omega
  -- Helper: a ∈ A1 ↔ ∃ C ∈ C2_in, a ∈ C; a ∈ A2 ↔ ∃ C ∈ C2_out, a ∈ C
  have hA1_iff : ∀ a, a ∈ A1 ↔ ∃ C ∈ C2_in, a ∈ C := by
    intro a; simp only [A1, C2_in, mem_filter, mem_univ, true_and, inC2, inC3]
    constructor
    · rintro ⟨⟨C, hC, haC⟩, ⟨P, hP, haP⟩⟩
      refine ⟨C, ⟨hC, P, hP, ?_⟩, haC⟩
      rcases blockUnion_laminar t (mem_filter.mp hC).1 (mem_filter.mp hP).1 with hd | hsub | hsub
      · exact absurd haP (disjoint_left.mp hd haC)
      · exact hsub
      · have := card_le_card hsub; rw [(mem_filter.mp hP).2, (mem_filter.mp hC).2] at this; omega
    · rintro ⟨C, ⟨hC, P, hP, hsub⟩, haC⟩
      exact ⟨⟨C, hC, haC⟩, ⟨P, hP, hsub haC⟩⟩
  have hA2_iff : ∀ a, a ∈ A2 ↔ ∃ C ∈ C2_out, a ∈ C := by
    intro a; simp only [A2, C2_out, mem_filter, mem_univ, true_and, inC2, inC3]
    constructor
    · rintro ⟨⟨C, hC, haC⟩, hno⟩
      refine ⟨C, ⟨hC, ?_⟩, haC⟩
      rintro ⟨P, hP, hsub⟩
      exact hno ⟨P, hP, hsub haC⟩
    · rintro ⟨C, ⟨hC, hno⟩, haC⟩
      refine ⟨⟨C, hC, haC⟩, ?_⟩
      rintro ⟨P, hP, haP⟩
      apply hno
      refine ⟨P, hP, ?_⟩
      rcases blockUnion_laminar t (mem_filter.mp hC).1 (mem_filter.mp hP).1 with hd | hsub | hsub
      · exact absurd haP (disjoint_left.mp hd haC)
      · exact hsub
      · have := card_le_card hsub; rw [(mem_filter.mp hP).2, (mem_filter.mp hC).2] at this; omega
  -- D1.card = C2_in.card = r
  have hD1_card : D1.card = r := by
    rw [← hC2_in_card]
    symm
    refine card_bij (fun C hC => Classical.choose (hC2_depth C (mem_filter.mp hC).1)) ?_ ?_ ?_
    · intro C hC
      have hspec := Classical.choose_spec (hC2_depth C (mem_filter.mp hC).1)
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC).1).2]; omega)
      exact mem_image.mpr ⟨a, (hA1_iff a).mpr ⟨C, hC, ha⟩, hspec a ha⟩
    · intro C1 hC1 C2' hC2' heq
      have h1 := Classical.choose_spec (hC2_depth C1 (mem_filter.mp hC1).1)
      have h2 := Classical.choose_spec (hC2_depth C2' (mem_filter.mp hC2').1)
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC1).1).2]; omega)
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC2').1).2]; omega)
      exact hC2_depth_inj C1 (mem_filter.mp hC1).1 C2' (mem_filter.mp hC2').1 a ha b hb
        ((h1 a ha).trans (heq.trans (h2 b hb).symm))
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      obtain ⟨C, hC, haC⟩ := (hA1_iff a).mp ha
      exact ⟨C, hC, (Classical.choose_spec (hC2_depth C (mem_filter.mp hC).1) a haC).symm⟩
  -- D2.card = C2_out.card = c - r
  have hD2_card : D2.card = c - r := by
    rw [← hC2_out_card]
    symm
    refine card_bij (fun C hC => Classical.choose (hC2_depth C (mem_filter.mp hC).1)) ?_ ?_ ?_
    · intro C hC
      have hspec := Classical.choose_spec (hC2_depth C (mem_filter.mp hC).1)
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC).1).2]; omega)
      exact mem_image.mpr ⟨a, (hA2_iff a).mpr ⟨C, hC, ha⟩, hspec a ha⟩
    · intro C1 hC1 C2' hC2' heq
      have h1 := Classical.choose_spec (hC2_depth C1 (mem_filter.mp hC1).1)
      have h2 := Classical.choose_spec (hC2_depth C2' (mem_filter.mp hC2').1)
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC1).1).2]; omega)
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_filter.mp hC2').1).2]; omega)
      exact hC2_depth_inj C1 (mem_filter.mp hC1).1 C2' (mem_filter.mp hC2').1 a ha b hb
        ((h1 a ha).trans (heq.trans (h2 b hb).symm))
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      obtain ⟨C, hC, haC⟩ := (hA2_iff a).mp ha
      exact ⟨C, hC, (Classical.choose_spec (hC2_depth C (mem_filter.mp hC).1) a haC).symm⟩
  -- On non-cherry leaves, `depth` is injective
  have hdepth_inj_noncherry : ∀ a b : Fin (m + 1), ¬ inC2 a → depth a = depth b → a = b := by
    intro a b hna hab
    by_contra hne
    exact hna ⟨{a, b}, (leafDepth_eq_iff_cherry hm t hne).mp hab, mem_insert_self _ _⟩
  -- A3.card = r and D3.card = A3.card = r
  have hA3_card : A3.card = r := by
    symm
    refine card_bij (fun P hP => Classical.choose (Classical.choose_spec (pitchfork_decomp t hP)).2)
      ?_ ?_ ?_
    · intro P hP
      obtain ⟨hC, z, hsub, hzP, hzC, hPins, _, _⟩ := Classical.choose_spec (pitchfork_decomp t hP)
      have hz_spec := Classical.choose_spec (Classical.choose_spec (pitchfork_decomp t hP)).2
      set z' := Classical.choose (Classical.choose_spec (pitchfork_decomp t hP)).2
      obtain ⟨_, hz'P, hz'C, _, huniqC, _⟩ := hz_spec
      simp only [A3, mem_filter, mem_univ, true_and, inC2, inC3]
      refine ⟨?_, P, hP, hz'P⟩
      rintro ⟨C', hC', hz'C'⟩
      rcases blockUnion_laminar t (mem_filter.mp hC').1 (mem_filter.mp hP).1 with hd | hsub' | hsub'
      · exact disjoint_left.mp hd hz'C' hz'P
      · exact hz'C ((huniqC C' hC' hsub') ▸ hz'C')
      · have := card_le_card hsub'; rw [(mem_filter.mp hP).2, (mem_filter.mp hC').2] at this; omega
    · intro P1 hP1 P2 hP2 heq
      have hz1 := (Classical.choose_spec (Classical.choose_spec (pitchfork_decomp t hP1)).2).2.1
      have hz2 := (Classical.choose_spec (Classical.choose_spec (pitchfork_decomp t hP2)).2).2.1
      by_contra hne
      exact disjoint_left.mp (blocksOfCard_pairwiseDisjoint t hP1 hP2 hne) hz1 (heq ▸ hz2)
    · intro a ha
      simp only [A3, mem_filter, mem_univ, true_and, inC2, inC3] at ha
      obtain ⟨hna, P, hP, haP⟩ := ha
      refine ⟨P, hP, ?_⟩
      have hz_spec := Classical.choose_spec (Classical.choose_spec (pitchfork_decomp t hP)).2
      exact (hz_spec.2.2.2.2.2 a haP (fun C' hC' haC' => hna ⟨C', hC', haC'⟩)).symm
  have hD3_card : D3.card = r := by
    rw [← hA3_card]
    exact card_image_of_injOn fun a ha b hb hab =>
      hdepth_inj_noncherry a b (mem_filter.mp ha).2.1 hab
  -- A1.card + A2.card = 2 * c
  have hA12_card : (A1 ∪ A2).card = 2 * c := by
    have hset : A1 ∪ A2 = C2.biUnion id := by
      ext a
      simp only [A1, A2, mem_union, mem_filter, mem_univ, true_and, mem_biUnion, id, inC2]
      by_cases h2 : ∃ C ∈ C2, a ∈ C <;> by_cases h3 : inC3 a <;> simp [h2, h3]
    rw [hset, card_biUnion]
    · simp only [id]
      have hcard2 : ∀ C ∈ C2, C.card = 2 := fun C hC => (mem_filter.mp hC).2
      rw [sum_congr rfl hcard2, sum_const, smul_eq_mul, mul_comm]
      rfl
    · intro C1 hC1 C2' hC2' hne
      exact blocksOfCard_pairwiseDisjoint t hC1 hC2' hne
  -- A4.card = m + 1 - 2 * c - r and D4.card = A4.card
  have hA_disj12 : Disjoint A1 A2 := disjoint_left.mpr fun a h1 h2 =>
    (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hA_disj12_3 : Disjoint (A1 ∪ A2) A3 := disjoint_left.mpr fun a h1 h2 => by
    rw [mem_union] at h1
    rcases h1 with h1 | h1
    · exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    · exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have hA_disj123_4 : Disjoint (A1 ∪ A2 ∪ A3) A4 := disjoint_left.mpr fun a h1 h2 => by
    simp only [A1, A2, A3, A4, mem_union, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h⟩
    · exact h2.1 h
    · exact h2.1 h
    · exact h2.2 h
  have htot : (A1 ∪ A2).card + A3.card + A4.card = m + 1 := by
    have hu : A1 ∪ A2 ∪ A3 ∪ A4 = (univ : Finset (Fin (m + 1))) := by
      ext a
      simp only [A1, A2, A3, A4, mem_union, mem_filter, mem_univ, true_and]
      by_cases h2 : inC2 a <;> by_cases h3 : inC3 a <;> simp [h2, h3]
    rw [← card_union_of_disjoint hA_disj12_3, ← card_union_of_disjoint hA_disj123_4, hu,
      card_univ, Fintype.card_fin]
  have h2cr_le : 2 * c + r ≤ m + 1 := by omega
  have hD4_card : D4.card = m + 1 - 2 * c - r := by
    have hA4_card : A4.card = m + 1 - 2 * c - r := by omega
    rw [← hA4_card]
    exact card_image_of_injOn fun a ha b hb hab =>
      hdepth_inj_noncherry a b (mem_filter.mp ha).2.1 hab
  -- Evaluate the sum on each of the 4 disjoint pieces D1, D2, D3, D4
  dsimp only
  let term (d : ℕ) : MvPolynomial Bool ℚ :=
    if h : ∃ a : Fin (m + 1), depth a = d then
      MvPolynomial.monomial (markDegrees (liftCount 2 t (Classical.choose h).val)
        (liftCount 3 t (Classical.choose h).val)) (1 : ℚ)
    else 0
  change (∑ d ∈ (univ : Finset (Fin (m + 1))).image depth, term d) = _
  rw [hunion, sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
    sum_union (disjoint_union_left.mpr ⟨h13, h23⟩), sum_union h12]
  have hsum_piece : ∀ (A : Finset (Fin (m + 1))) (k2 k3 : ℕ),
      (∀ a ∈ A, liftCount 2 t a.val = k2 ∧ liftCount 3 t a.val = k3) →
      (∑ d ∈ A.image depth, term d) =
      ((A.image depth).card : ℚ) • MvPolynomial.monomial (markDegrees k2 k3) (1 : ℚ) := by
    intro A k2 k3 hA
    have hcongr : ∀ d ∈ A.image depth,
        term d = MvPolynomial.monomial (markDegrees k2 k3) (1 : ℚ) := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      have hex : ∃ u : Fin (m + 1), depth u = depth a := ⟨a, rfl⟩
      dsimp only [term]
      rw [dite_eq_left hex]
      set u := Classical.choose hex
      have hu : depth u = depth a := Classical.choose_spec hex
      have hcls := hsame_class u a hu
      have h2u : liftCount 2 t u.val = liftCount 2 t a.val := by
        rw [liftCount_two_eq, liftCount_two_eq]
        change t.cherries + (if inC2 u then 0 else 1) = t.cherries + (if inC2 a then 0 else 1)
        simp [hcls.1]
      have h3u : liftCount 3 t u.val = liftCount 3 t a.val := by
        rw [liftCount_three_eq, liftCount_three_eq]
        change t.pitchforks + (if inC2 u then 1 else 0) - (if inC3 u then 1 else 0) =
          t.pitchforks + (if inC2 a then 1 else 0) - (if inC3 a then 1 else 0)
        simp [hcls.1, hcls.2]
      rw [h2u, h3u, (hA a ha).1, (hA a ha).2]
    rw [sum_congr rfl hcongr, sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
  have hS1 : (∑ d ∈ D1, term d) =
      (r : ℚ) • MvPolynomial.monomial (markDegrees c r) (1 : ℚ) := by
    have h := hsum_piece A1 c r fun a ha => by
      simp only [A1, mem_filter, mem_univ, true_and] at ha
      rw [liftCount_two_eq, liftCount_three_eq]
      have h1 : ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := ha.1
      have h2 : ∃ P ∈ blocksOfCard 3 (partitionsOf t), a ∈ P := ha.2
      simp only [h1, h2, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    rwa [hD1_card] at h
  have hS2 : (∑ d ∈ D2, term d) =
      ((c - r : ℕ) : ℚ) • MvPolynomial.monomial (markDegrees c (r + 1)) 1 := by
    have h := hsum_piece A2 c (r + 1) fun a ha => by
      simp only [A2, mem_filter, mem_univ, true_and] at ha
      rw [liftCount_two_eq, liftCount_three_eq]
      have h1 : ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := ha.1
      have h2 : ¬ ∃ P ∈ blocksOfCard 3 (partitionsOf t), a ∈ P := ha.2
      simp only [h1, h2, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    rwa [hD2_card] at h
  have hS3 : (∑ d ∈ D3, term d) =
      (r : ℚ) • MvPolynomial.monomial (markDegrees (c + 1) (r - 1)) 1 := by
    have h := hsum_piece A3 (c + 1) (r - 1) fun a ha => by
      simp only [A3, mem_filter, mem_univ, true_and] at ha
      rw [liftCount_two_eq, liftCount_three_eq]
      have h1 : ¬ ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := ha.1
      have h2 : ∃ P ∈ blocksOfCard 3 (partitionsOf t), a ∈ P := ha.2
      simp only [h1, h2, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    rwa [hD3_card] at h
  have hS4 : (∑ d ∈ D4, term d) =
      ((m + 1 - 2 * c - r : ℕ) : ℚ) • MvPolynomial.monomial (markDegrees (c + 1) r) 1 := by
    have h := hsum_piece A4 (c + 1) r fun a ha => by
      simp only [A4, mem_filter, mem_univ, true_and] at ha
      rw [liftCount_two_eq, liftCount_three_eq]
      have h1 : ¬ ∃ C ∈ blocksOfCard 2 (partitionsOf t), a ∈ C := ha.1
      have h2 : ¬ ∃ P ∈ blocksOfCard 3 (partitionsOf t), a ∈ P := ha.2
      simp only [h1, h2, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    rwa [hD4_card] at h
  rw [hS1, hS2, hS3, hS4]
  -- Algebraic identity in MvPolynomial Bool ℚ
  have hp := pderiv_monomial_markDegrees c r
  rw [hp.1, hp.2]
  have hcr : ((c - r : ℕ) : ℚ) = (c : ℚ) - (r : ℚ) := Nat.cast_sub hr_le_c
  have hmcr : ((m + 1 - 2 * c - r : ℕ) : ℚ) = (m + 1 : ℚ) - 2 * (c : ℚ) - (r : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hcr, hmcr, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_add, Nat.cast_one]
  set x : MvPolynomial Bool ℚ := MvPolynomial.X false
  set v : MvPolynomial Bool ℚ := MvPolynomial.X true
  set M00 := MvPolynomial.monomial (markDegrees c r) (1 : ℚ)
  set M01 := MvPolynomial.monomial (markDegrees c (r + 1)) (1 : ℚ)
  set M10 := MvPolynomial.monomial (markDegrees (c + 1) r) (1 : ℚ)
  set M1m := MvPolynomial.monomial (markDegrees (c + 1) (r - 1)) (1 : ℚ)
  set M0m := MvPolynomial.monomial (markDegrees c (r - 1)) (1 : ℚ)
  set Mm0 := MvPolynomial.monomial (markDegrees (c - 1) r) (1 : ℚ)
  have hx00 : x * M00 = M10 := (mul_X_monomial_markDegrees c r).1
  have hv00 : v * M00 = M01 := (mul_X_monomial_markDegrees c r).2
  have hx0m : x * M0m = M1m := (mul_X_monomial_markDegrees c (r - 1)).1
  have hr_v : (r : ℚ) • (v * M0m) = (r : ℚ) • M00 := by
    rcases r with _ | r
    · simp
    · dsimp only [v, M0m, M00]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).2]
  have hr_xv : (r : ℚ) • (x * (v * M0m)) = (r : ℚ) • M10 := by
    rcases r with _ | r
    · simp
    · dsimp only [x, v, M0m, M10]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).2, (mul_X_monomial_markDegrees c (r + 1)).1]
  have hr_vv : (r : ℚ) • (v * (v * M0m)) = (r : ℚ) • M01 := by
    rcases r with _ | r
    · simp
    · dsimp only [v, M0m, M01]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).2, (mul_X_monomial_markDegrees c (r + 1)).2]
  have hc_x : (c : ℚ) • (x * Mm0) = (c : ℚ) • M00 := by
    rcases c with _ | c
    · simp
    · dsimp only [x, Mm0, M00]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).1]
  have hc_xv : (c : ℚ) • (v * (x * Mm0)) = (c : ℚ) • M01 := by
    rcases c with _ | c
    · simp
    · dsimp only [x, v, Mm0, M01]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).1, (mul_X_monomial_markDegrees (c + 1) r).2]
  have hc_xx : (c : ℚ) • (x * (x * Mm0)) = (c : ℚ) • M10 := by
    rcases c with _ | c
    · simp
    · dsimp only [x, Mm0, M10]
      simp only [Nat.add_sub_cancel]
      rw [(mul_X_monomial_markDegrees c r).1, (mul_X_monomial_markDegrees (c + 1) r).1]
  have hterm1 : (v + x) * (1 - v) * ((r : ℚ) • M0m) =
      (r : ℚ) • M00 - (r : ℚ) • M01 + (r : ℚ) • M1m - (r : ℚ) • M10 := by
    rw [mul_smul_comm]
    have hexp : (v + x) * (1 - v) * M0m = v * M0m - v * (v * M0m) + x * M0m - x * (v * M0m) := by
      ring
    rw [hexp, smul_sub, smul_add, smul_sub, hr_v, hr_vv, hx0m, hr_xv]
  have hterm2 : ((m : ℚ) + 1) • (x * M00) = ((m : ℚ) + 1) • M10 := by rw [hx00]
  have hterm3 : x * (v - 2 * x) * ((c : ℚ) • Mm0) =
      (c : ℚ) • M01 - (2 * (c : ℚ)) • M10 := by
    rw [mul_smul_comm]
    have hexp : x * (v - 2 * x) * Mm0 = v * (x * Mm0) - (2 : ℚ) • (x * (x * Mm0)) := by
      rw [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp, smul_sub, hc_xv, smul_comm (c : ℚ) (2 : ℚ), hc_xx, smul_smul, mul_comm]
  rw [hterm1, hterm2, hterm3]
  simp only [sub_smul]
  abel

/-- **Joint cherry–pitchfork recurrence** (Disanto and Wiehe, Proposition 3). For $m\ge 1$,
let $P_m(x,v)$ count unordered ranked shapes on $m+1$ leaves, once per shape, with $x$ marking
cherries and $v$ pitchforks. In the rational polynomial ring in $x$ and $v$, the recurrence is

$$
P_{m+1}=(v+x)(1-v)\,\partial_v P_m+(m+1)xP_m+x(v-2x)\,\partial_x P_m.
$$

The initial polynomial is $P_1=x$. The index $m$ counts internal ranks, not leaves. -/
public theorem jointPolynomial_succ (m : ℕ) (hm : 0 < m) :
    let x : MvPolynomial Bool ℚ := MvPolynomial.X false
    let v : MvPolynomial Bool ℚ := MvPolynomial.X true
    let P := jointPolynomial m
    jointPolynomial (m + 1) = (v + x) * (1 - v) * MvPolynomial.pderiv true P +
      (m + 1 : ℕ) • (x * P) + x * (v - 2 * x) * MvPolynomial.pderiv false P := by
  classical
  -- Rewrite jointPolynomial in terms of `hKey` images
  have hpoly_hKey : ∀ n : ℕ, jointPolynomial n =
      ∑ K ∈ (univ : Finset (RankedHistory (n + 1))).image hKey,
        if h : ∃ t : RankedHistory (n + 1), hKey t = K then
          MvPolynomial.monomial (markDegrees (Classical.choose h).cherries
            (Classical.choose h).pitchforks) (1 : ℚ)
        else 0 := by
    intro n
    rw [jointPolynomial]
    refine sum_bij (fun mk hmk => hKey (Classical.choose (mem_image.mp hmk))) ?_ ?_ ?_ ?_
    · intro mk hmk
      exact mem_image_of_mem _ (mem_univ _)
    · intro mk1 hmk1 mk2 hmk2 heq
      have h1 := (Classical.choose_spec (mem_image.mp hmk1)).2
      have h2 := (Classical.choose_spec (mem_image.mp hmk2)).2
      have hf : (Classical.choose (mem_image.mp hmk1)).fMatrix =
          (Classical.choose (mem_image.mp hmk2)).fMatrix :=
        (fMatrix_eq_iff_depthKey (Nat.succ_pos n) _ _).mpr heq
      have hsh : (Classical.choose (mem_image.mp hmk1)).rankedTreeShape =
          (Classical.choose (mem_image.mp hmk2)).rankedTreeShape :=
        (RankedHistory.rankedTreeShape_eq_iff _ _).mpr
          ((RankedHistory.fMatrix_eq_fMatrix_iff _ _).mp hf)
      rw [← h1, ← h2]
      exact (markedKey_eq_iff _ _).mpr hsh
    · intro K hK
      obtain ⟨t, -, rfl⟩ := mem_image.mp hK
      refine ⟨markedKey t, mem_image_of_mem _ (mem_univ t), ?_⟩
      have hspec :=
        (Classical.choose_spec (mem_image.mp (mem_image_of_mem markedKey (mem_univ t)))).2
      exact (fMatrix_eq_iff_depthKey (Nat.succ_pos n) _ _).mp (congrArg Prod.fst hspec)
    · intro mk hmk
      set t := Classical.choose (mem_image.mp hmk)
      have ht : markedKey t = mk := (Classical.choose_spec (mem_image.mp hmk)).2
      have hex : ∃ s : RankedHistory (n + 1), hKey s = hKey t := ⟨t, rfl⟩
      rw [dite_eq_left hex]
      set s := Classical.choose hex
      have hs : hKey s = hKey t := Classical.choose_spec hex
      have hmk_eq : markedKey s = markedKey t :=
        (markedKey_eq_iff s t).mpr ((RankedHistory.rankedTreeShape_eq_iff s t).mpr
          ((RankedHistory.fMatrix_eq_fMatrix_iff s t).mp
            ((fMatrix_eq_iff_depthKey (Nat.succ_pos n) s t).mpr hs)))
      rw [← ht, ← hmk_eq]
      rfl
  dsimp only
  let S := (univ : Finset (RankedHistory (m + 1))).image hKey
  let S' := (univ : Finset (RankedHistory (m + 2))).image hKey
  -- Decompose S' as a disjoint biUnion over K ∈ S
  have hmem_S (K : List ℕ) (hK : K ∈ S) : ∃ t : RankedHistory (m + 1), hKey t = K := by
    obtain ⟨t, -, ht⟩ := mem_image.mp hK; exact ⟨t, ht⟩
  let rep (K : List ℕ) (hK : K ∈ S) : RankedHistory (m + 1) :=
    Classical.choose (hmem_S K hK)
  have hrep (K : List ℕ) (hK : K ∈ S) : hKey (rep K hK) = K :=
    Classical.choose_spec (hmem_S K hK)
  let depths (K : List ℕ) : Finset ℕ :=
    if hK : K ∈ S then
      (univ : Finset (Fin (m + 1))).image (fun a => leafDepth (stepPairs (rep K hK)) a.val)
    else ∅
  have hS'_eq : S' = S.biUnion fun K => (depths K).image (fun d => d :: K) := by
    ext L
    simp only [S', mem_image, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨⟨p, t⟩, rfl⟩ := (consH_bijective m).2 h
      have hK : hKey t ∈ S := mem_image_of_mem _ (mem_univ t)
      refine ⟨hKey t, hK, ?_⟩
      refine ⟨leafDepth (stepPairs t) (pairPos p).1, ?_, by rw [hKey_consH, consKey]⟩
      dsimp only [depths]
      rw [dite_eq_left hK, mem_image]
      -- Since hKey (rep (hKey t) hK) = hKey t, they have the same set of leafDepths!
      have hsame_f : (rep (hKey t) hK).fMatrix = t.fMatrix :=
        (fMatrix_eq_iff_depthKey (Nat.succ_pos m) _ _).mpr (hrep _ hK)
      obtain ⟨σ, hσ⟩ := (RankedHistory.fMatrix_eq_fMatrix_iff _ _).mp hsame_f
      have hp1 : (pairPos p).1 < m + 1 := by have := pairPos_lt p; omega
      let a : Fin (m + 1) := ⟨(pairPos p).1, hp1⟩
      refine ⟨σ.symm a, mem_univ _, ?_⟩
      -- Show leafDepth (stepPairs (rep ...)) (σ.symm a) = leafDepth (stepPairs t) a
      have hvs1 := validSteps_stepPairs (Nat.succ_pos m) (rep (hKey t) hK)
      have hvs2 := validSteps_stepPairs (Nat.succ_pos m) t
      have hsp1 (k : ℕ) (hk : k < m + 1) :
          {σ.symm a} ∈ (partitionsOf (rep (hKey t) hK)).getD k ∅ ↔
            k < leafDepth (stepPairs (rep (hKey t) hK)) (σ.symm a).val := by
        rw [partitionsOf_eq]
        exact leafDepth_spec _ (m + 1) hvs1 _ (σ.symm a).2 k hk
      have hsp2 (k : ℕ) (hk : k < m + 1) :
          {a} ∈ (partitionsOf t).getD k ∅ ↔ k < leafDepth (stepPairs t) a.val := by
        rw [partitionsOf_eq]
        exact leafDepth_spec _ (m + 1) hvs2 _ a.2 k hk
      have hiff (k : ℕ) (hk : k < m + 1) :
          {σ.symm a} ∈ (partitionsOf (rep (hKey t) hK)).getD k ∅ ↔
            {a} ∈ (partitionsOf t).getD k ∅ := by
        have hget : (partitionsOf t).getD k ∅ =
            σ • ((partitionsOf (rep (hKey t) hK)).getD k ∅) := by
          rw [← hσ, ← Finset.smul_finset_empty (a := σ), List.getD_map]
          simp only [Finset.smul_finset_empty]
        rw [hget, Finset.mem_smul_finset]
        constructor
        · intro hmem
          refine ⟨{σ.symm a}, hmem, ?_⟩
          simp
        · rintro ⟨B, hB, hBa⟩
          have hBeq : B = {σ.symm a} := by
            rw [← inv_smul_smul σ B, hBa]
            simp
          exact hBeq ▸ hB
      have hb1 := leafDepth_le _ (m + 1) hvs1 (by omega) _ (σ.symm a).2
      have hb2 := leafDepth_le _ (m + 1) hvs2 (by omega) _ a.2
      change leafDepth (stepPairs (rep (hKey t) hK)) (σ.symm a).val = leafDepth (stepPairs t) a.val
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := (hsp2 _ (by omega)).mpr hlt
        have h2 := (hsp1 _ (by omega)).mp ((hiff _ (by omega)).mpr h1)
        omega
      · have h1 := (hsp1 _ (by omega)).mpr hlt
        have h2 := (hsp2 _ (by omega)).mp ((hiff _ (by omega)).mp h1)
        omega
    · rintro ⟨K, hK, hL⟩
      obtain ⟨d, hd, rfl⟩ := hL
      dsimp only [depths] at hd
      rw [dite_eq_left hK, mem_image] at hd
      obtain ⟨a, -, rfl⟩ := hd
      obtain ⟨p, hp⟩ := exists_pairPos_fst m a.val a.2
      refine ⟨consH m (p, rep K hK), ?_⟩
      rw [hKey_consH, consKey, hp, hrep K hK]
  have hS'_disj : (S : Set (List ℕ)).PairwiseDisjoint
      (fun K => (depths K).image (fun d => d :: K)) := by
    intro K1 _ K2 _ hne
    rw [Function.onFun, disjoint_left]
    intro L h1 h2
    obtain ⟨d1, -, rfl⟩ := mem_image.mp h1
    obtain ⟨d2, -, heq⟩ := mem_image.mp h2
    exact hne (List.cons.inj heq).2.symm
  rw [hpoly_hKey (m + 1)]
  change (∑ K ∈ S', _) = _
  rw [hS'_eq, sum_biUnion hS'_disj]
  rw [hpoly_hKey m, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun K hK => ?_
  have hexK : ∃ t : RankedHistory (m + 1), hKey t = K := hmem_S K hK
  rw [dite_eq_left hexK]
  have hrep_eq : Classical.choose hexK = rep K hK := rfl
  rw [hrep_eq]
  rw [sum_image (fun d1 _ d2 _ h => (List.cons.inj h).1)]
  dsimp only [depths]
  rw [dite_eq_left hK]
  rw [← single_shape_step_poly hm (rep K hK)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨a, -, rfl⟩ := mem_image.mp hd
  have hex_a : ∃ u : Fin (m + 1), leafDepth (stepPairs (rep K hK)) u.val =
      leafDepth (stepPairs (rep K hK)) a.val := ⟨a, rfl⟩
  rw [dite_eq_left hex_a]
  set u := Classical.choose hex_a
  have hu : leafDepth (stepPairs (rep K hK)) u.val = leafDepth (stepPairs (rep K hK)) a.val :=
    Classical.choose_spec hex_a
  obtain ⟨p, hp⟩ := exists_pairPos_fst m u.val u.2
  have hex_cons : ∃ h : RankedHistory (m + 2),
      hKey h = leafDepth (stepPairs (rep K hK)) a.val :: K :=
    ⟨consH m (p, rep K hK), by rw [hKey_consH, consKey, hp, hu, hrep K hK]⟩
  rw [dite_eq_left hex_cons]
  set h1 := Classical.choose hex_cons
  have hh1 : hKey h1 = leafDepth (stepPairs (rep K hK)) a.val :: K := Classical.choose_spec hex_cons
  have hh2 : hKey (consH m (p, rep K hK)) = leafDepth (stepPairs (rep K hK)) a.val :: K := by
    rw [hKey_consH, consKey, hp, hu, hrep K hK]
  have hmk_eq : markedKey h1 = markedKey (consH m (p, rep K hK)) :=
    (markedKey_eq_iff _ _).mpr ((RankedHistory.rankedTreeShape_eq_iff _ _).mpr
      ((RankedHistory.fMatrix_eq_fMatrix_iff _ _).mp
        ((fMatrix_eq_iff_depthKey (Nat.succ_pos (m + 1)) _ _).mpr (hh1.trans hh2.symm))))
  have hc_eq : h1.cherries = (consH m (p, rep K hK)).cherries :=
    congrArg (fun mk => mk.2.1) hmk_eq
  have hr_eq : h1.pitchforks = (consH m (p, rep K hK)).pitchforks :=
    congrArg (fun mk => mk.2.2) hmk_eq
  rw [hc_eq, hr_eq, RankedHistory.cherries, RankedHistory.pitchforks,
    historyBlockCount_consH m 2 le_rfl, historyBlockCount_consH m 3 (by omega), hp]

end Recurrence

/-! ### Part 2: Orbit–stabilizer fiber size and probability law (`randomJoining_joint_eq_coeff`) -/

section Probability

private lemma blocksAfter_update_of_le {n : ℕ} (h : RankedHistory n) (k : Fin (n - 1))
    (p : LineagePair (n - k)) :
    ∀ t ≤ (k : ℕ), blocksAfter (Function.update h k p) t = blocksAfter h t := by
  intro t ht
  rw [blocksAfter_eq, blocksAfter_eq]
  congr 1
  simp only [stepPairs, ← List.map_take]
  apply List.map_congr_left
  intro i hi
  have hilt : (i : ℕ) < t := by
    have := List.mem_take_iff_getElem.mp hi
    obtain ⟨j, hj, hji⟩ := this
    simp only [List.getElem_finRange] at hji
    rw [← hji]
    exact lt_of_lt_of_le hj (min_le_left _ _)
  have hne : i ≠ k := fun heq => by subst heq; omega
  rw [Function.update_of_ne hne]

private lemma blocksAfter_succ_eq {n : ℕ} (h : RankedHistory n) {t : ℕ} (ht : t < n - 1) :
    blocksAfter h (t + 1) =
      mergeBlocks (blocksAfter h t) (pairPos (h ⟨t, ht⟩)).1 (pairPos (h ⟨t, ht⟩)).2 := by
  rw [blocksAfter_eq, blocksAfter_eq]
  have hlt : t < (stepPairs h).length := by simp [stepPairs, ht]
  rw [List.take_succ_eq_append_getElem hlt, blocksFrom, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hfr : (List.finRange (n - 1))[t]'(by simpa using ht) = ⟨t, ht⟩ := by simp
  have hget : (stepPairs h)[t] = pairPos (h ⟨t, ht⟩) := by
    simp only [stepPairs, List.getElem_map]
    have heq : ∀ {i j : Fin (n - 1)}, i = j → pairPos (h i) = pairPos (h j) := by
      rintro i _ rfl; rfl
    exact heq hfr
  rw [hget]
  rfl

private lemma length_blocksAfter {n : ℕ} (h : RankedHistory n) {t : ℕ} (ht : t < n) :
    (blocksAfter h t).length = n - t := by
  induction t with
  | zero => simp [blocksAfter]
  | succ t ih =>
    rw [blocksAfter_succ_eq h (by omega), mergeBlocks, List.length_eraseIdx]
    have hlt := pairPos_lt (h ⟨t, by omega⟩)
    rw [List.length_set, ih (by omega)]
    simp only [hlt.2, ↓reduceIte]
    omega

private lemma mergeBlocks_toFinset_of_nodup {n : ℕ} (bs : List (Finset (Fin n)))
    (hnodup : bs.Nodup) {i j : ℕ} (hij : i < j) (hj : j < bs.length) :
    (mergeBlocks bs i j).toFinset =
      insert (bs[i] ∪ bs[j]) ((bs.toFinset.erase bs[i]).erase bs[j]) := by
  have hi : i < bs.length := lt_trans hij hj
  have hget_i : bs.getD i ∅ = bs[i] := List.getD_eq_getElem bs ∅ hi
  have hget_j : bs.getD j ∅ = bs[j] := List.getD_eq_getElem bs ∅ hj
  have hne_ij : bs[i] ≠ bs[j] := fun h =>
    ne_of_lt hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
  rw [mergeBlocks, hget_i, hget_j]
  ext C
  simp only [List.mem_toFinset, mem_insert, mem_erase]
  constructor
  · intro hC
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
    rw [List.length_eraseIdx, List.length_set] at hk
    simp only [hj, ↓reduceIte] at hk
    rw [List.getElem_eraseIdx]
    split_ifs with hkj
    · rw [List.getElem_set]
      split_ifs with hki
      · exact Or.inl rfl
      · right
        have hk_lt : k < bs.length := by omega
        have hne_j : bs[k] ≠ bs[j] := fun h =>
          ne_of_lt hkj (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨k, hk_lt⟩) (a₂ := ⟨j, hj⟩) h))
        have hne_i : bs[k] ≠ bs[i] := fun h =>
          hki (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨k, hk_lt⟩) (a₂ := ⟨i, hi⟩) h)).symm
        exact ⟨hne_j, hne_i, List.getElem_mem hk_lt⟩
    · rw [List.getElem_set]
      split_ifs with hki
      · omega
      · right
        have hk1_lt : k + 1 < bs.length := by omega
        have hne_j : bs[k + 1] ≠ bs[j] := fun h =>
          (show k + 1 ≠ j by omega) (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨k + 1, hk1_lt⟩) (a₂ := ⟨j, hj⟩) h))
        have hne_i : bs[k + 1] ≠ bs[i] := fun h =>
          (show k + 1 ≠ i by omega) (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨k + 1, hk1_lt⟩) (a₂ := ⟨i, hi⟩) h))
        exact ⟨hne_j, hne_i, List.getElem_mem hk1_lt⟩
  · rintro (rfl | ⟨hne_j, hne_i, hC⟩)
    · have hi' : i < ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j).length := by
        rw [List.length_eraseIdx, List.length_set]; simp only [hj, ↓reduceIte]; omega
      have hval : ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j)[i]'hi' = bs[i] ∪ bs[j] := by
        rw [List.getElem_eraseIdx, dite_eq_left hij, List.getElem_set_self]
      have hmem := List.getElem_mem hi'
      rwa [hval] at hmem
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
      have hki : k ≠ i := fun h => hne_i (by subst h; rfl)
      have hkj : k ≠ j := fun h => hne_j (by subst h; rfl)
      by_cases hlt : k < j
      · have hk' : k < ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j).length := by
          rw [List.length_eraseIdx, List.length_set]; simp only [hj, ↓reduceIte]; omega
        have hval : ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j)[k]'hk' = bs[k] := by
          rw [List.getElem_eraseIdx, dite_eq_left hlt, List.getElem_set_ne (Ne.symm hki)]
        rw [← hval]
        exact List.getElem_mem hk'
      · have hk' : k - 1 < ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j).length := by
          rw [List.length_eraseIdx, List.length_set]; simp only [hj, ↓reduceIte]; omega
        have hval : ((bs.set i (bs[i] ∪ bs[j])).eraseIdx j)[k - 1]'hk' = bs[k] := by
          rw [List.getElem_eraseIdx, dite_eq_right (by omega),
            List.getElem_set_ne (by omega)]
          simp [show k - 1 + 1 = k by omega]
        rw [← hval]
        exact List.getElem_mem hk'

private lemma exists_relabel {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (h : RankedHistory (m + 1)) :
    ∃ h' : RankedHistory (m + 1), partitionsOf h' = (partitionsOf h).map (σ • ·) := by
  have hcardP : ∀ t < m + 1, ((partitionsOf h).getD t ∅).card = m + 1 - t := fun t ht =>
    h.toLabeledRankedHistory.card_lineages_of_isochronous ht
  have hprefix : ∀ k ≤ m, ∃ h' : RankedHistory (m + 1),
      ∀ t ≤ k, (blocksAfter h' t).toFinset = σ • (partitionsOf h).getD t ∅ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Classical.ofNonempty, fun t ht => ?_⟩
      obtain rfl : t = 0 := by omega
      rw [blocksAfter, List.take_zero, List.foldl_nil, partitionsOf_getD_zero]
      ext B
      simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Finset.mem_smul_finset, mem_image, mem_univ]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨{σ.symm a}, ⟨σ.symm a, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨σ a, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨h', hh'⟩ := ih (by omega)
      have hnodup : (blocksAfter h' k).Nodup := by
        rw [← List.dedup_eq_self]
        exact List.Sublist.eq_of_length (List.dedup_sublist _) (by
          rw [← List.card_toFinset, hh' k le_rfl, card_smul_finset,
            hcardP k (by omega), length_blocksAfter h' (by omega)])
      obtain ⟨X, hX, Y, hY, hXY, hstep⟩ := partitionsOf_getD_succ h (t := k) (by omega)
      have hlen : (blocksAfter h' k).length = m + 1 - k := length_blocksAfter h' (by omega)
      have hσX : σ • X ∈ blocksAfter h' k := by
        rw [← List.mem_toFinset, hh' k le_rfl]
        exact smul_mem_smul_finset hX
      have hσY : σ • Y ∈ blocksAfter h' k := by
        rw [← List.mem_toFinset, hh' k le_rfl]
        exact smul_mem_smul_finset hY
      obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hσX
      obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hσY
      have hij_ne : i ≠ j := by
        intro heq; subst heq
        exact hXY (smul_left_cancel σ (hbi.symm.trans hbj))
      let p : LineagePair (m + 1 - k) :=
        ⟨{⟨i, by omega⟩, ⟨j, by omega⟩}, card_pair (by simp [Fin.ext_iff, hij_ne])⟩
      refine ⟨Function.update h' ⟨k, by omega⟩ p, fun t ht => ?_⟩
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [blocksAfter_update_of_le h' ⟨k, by omega⟩ p t (by dsimp; omega)]
        exact hh' t (by omega)
      · rw [blocksAfter_succ_eq _ (by omega), Function.update_self,
          blocksAfter_update_of_le h' ⟨k, by omega⟩ p k le_rfl]
        have hpair_pos : pairPos p = (min i j, max i j) := by
          rcases lt_or_gt_of_ne hij_ne with hlt | hlt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            exact pairPos_pair p ⟨i, by omega⟩ ⟨j, by omega⟩ hlt rfl
          · rw [min_eq_right hlt.le, max_eq_left hlt.le]
            exact pairPos_pair p ⟨j, by omega⟩ ⟨i, by omega⟩ hlt (Finset.pair_comm _ _)
        rw [hpair_pos]
        have hlt_mm : min i j < max i j := by omega
        have hmax_lt : max i j < (blocksAfter h' k).length := by omega
        rw [mergeBlocks_toFinset_of_nodup _ hnodup hlt_mm hmax_lt, hh' k le_rfl, hstep]
        have hsmul_erase : ∀ (S : Finset (Finset (Fin (m + 1)))) (A : Finset (Fin (m + 1))),
            σ • (S.erase A) = (σ • S).erase (σ • A) := by
          intro S A; ext B
          simp only [mem_smul_finset, mem_erase]
          constructor
          · rintro ⟨C, ⟨hCA, hCS⟩, rfl⟩
            exact ⟨fun heq => hCA (smul_left_cancel σ heq), C, hCS, rfl⟩
          · rintro ⟨hB, C, hCS, rfl⟩
            exact ⟨C, ⟨fun heq => hB (by rw [heq]), hCS⟩, rfl⟩
        have hsmul_step : σ • insert (X ∪ Y) ((((partitionsOf h).getD k ∅).erase X).erase Y) =
            insert (σ • X ∪ σ • Y)
              (((σ • (partitionsOf h).getD k ∅).erase (σ • X)).erase (σ • Y)) := by
          rw [smul_finset_insert, smul_finset_union, hsmul_erase, hsmul_erase]
        rw [hsmul_step]
        rcases lt_or_gt_of_ne hij_ne with hlt | hlt
        · simp only [min_eq_left hlt.le, max_eq_right hlt.le, hbi, hbj]
        · simp only [min_eq_right hlt.le, max_eq_left hlt.le, hbi, hbj, union_comm,
            erase_right_comm]
  obtain ⟨h', hh'⟩ := hprefix m le_rfl
  refine ⟨h', List.ext_getElem (by simp [length_partitionsOf]) fun t ht1 ht2 => ?_⟩
  have htn : t < m + 1 := by rwa [length_partitionsOf] at ht1
  have h1 : (partitionsOf h')[t] = (blocksAfter h' t).toFinset := by
    simp [partitionsOf, blocksOf]
  have h2 : ((partitionsOf h).map (σ • ·))[t] = σ • (partitionsOf h).getD t ∅ := by
    rw [List.getElem_map, List.getD_eq_getElem _ _ (by rw [length_partitionsOf]; exact htn)]
  rw [h1, h2, hh' t (by omega)]

private lemma mem_stab_iff {m : ℕ} (hm : 0 < m) (h : RankedHistory (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) :
    (partitionsOf h).map (σ • ·) = partitionsOf h ↔
      (∀ C ∈ blocksOfCard 2 (partitionsOf h), σ • C = C) ∧
      (∀ a : Fin (m + 1), (∀ C ∈ blocksOfCard 2 (partitionsOf h), a ∉ C) → σ a = a) := by
  have hmap_iff : (partitionsOf h).map (σ • ·) = partitionsOf h ↔
      ∀ t < m + 1, σ • (partitionsOf h).getD t ∅ = (partitionsOf h).getD t ∅ := by
    constructor
    · intro heq t ht
      have h1 := congrArg (fun L => L.getD t ∅) heq
      rwa [← Finset.smul_finset_empty (a := σ), List.getD_map] at h1
    · intro hall
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      have htn : t < m + 1 := by rwa [length_partitionsOf] at ht2
      rw [List.getElem_map]
      have h1 := hall t htn
      rwa [List.getD_eq_getElem _ _ ht2] at h1
  rw [hmap_iff]
  constructor
  · intro hfix
    have hfix_ge2 : ∀ B ∈ blockUnion (partitionsOf h), 2 ≤ B.card → σ • B = B := by
      intro B hBU hB2
      obtain ⟨t, ht, hnot, hmem, X, hX, Y, hY, _, _, _, hstep⟩ :=
        exists_creation_step h hBU hB2
      have hσmem : σ • B ∈ (partitionsOf h).getD (t + 1) ∅ := by
        rw [← hfix (t + 1) ht]; exact smul_mem_smul_finset hmem
      have hσnot : σ • B ∉ (partitionsOf h).getD t ∅ := by
        intro hcontra
        rw [← hfix t (by omega), smul_mem_smul_finset_iff] at hcontra
        exact hnot hcontra
      rw [hstep, mem_insert] at hσmem
      rcases hσmem with heq | hmem'
      · exact heq
      · exact absurd (mem_of_mem_erase (mem_of_mem_erase hmem')) hσnot
    refine ⟨fun C hC => hfix_ge2 C (mem_filter.mp hC).1 (by rw [(mem_filter.mp hC).2]), ?_⟩
    intro a hno
    -- Find first step where `{a}` leaves the partition
    have hroot : {a} ∉ (partitionsOf h).getD m ∅ := by
      have hpred := partitionsOf_getD_pred h (Nat.succ_ne_zero m)
      simp only [Nat.add_sub_cancel] at hpred
      rw [hpred, mem_singleton]
      intro heq
      have hcard := congrArg Finset.card heq
      rw [card_singleton, card_univ, Fintype.card_fin] at hcard
      omega
    have hex : ∃ k, k < m + 1 ∧ {a} ∉ (partitionsOf h).getD k ∅ := ⟨m, Nat.lt_succ_self m, hroot⟩
    let k := Nat.find hex
    have hk : k < m + 1 ∧ {a} ∉ (partitionsOf h).getD k ∅ := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h0
      have hmem0 : {a} ∈ (partitionsOf h).getD 0 ∅ := by
        rw [partitionsOf_getD_zero]; exact mem_image_of_mem _ (mem_univ a)
      exact (h0 ▸ hk.2) hmem0
    obtain ⟨t, hkt⟩ : ∃ t, k = t + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hkt] at hk
    have ha_in : {a} ∈ (partitionsOf h).getD t ∅ := by
      by_contra hnot
      exact Nat.find_min hex (show t < k by omega) ⟨by omega, hnot⟩
    obtain ⟨X, hX, Y, hY, hXY, hstep⟩ := partitionsOf_getD_succ h hk.1
    have hdisj : Disjoint X Y :=
      (part_pairwiseDisjoint_and_cover h t (by omega)).1 X hX Y hY hXY
    have ha_xy : {a} = X ∨ {a} = Y := by
      by_contra hnot; push Not at hnot
      exact hk.2 (hstep ▸
        mem_insert_of_mem (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, ha_in⟩⟩))
    have hσ_in : {σ a} ∈ (partitionsOf h).getD t ∅ := by
      have : σ • ({a} : Finset (Fin (m + 1))) ∈ (partitionsOf h).getD t ∅ := by
        rw [← hfix t (by omega)]; exact smul_mem_smul_finset ha_in
      simpa using this
    have hσ_out : {σ a} ∉ (partitionsOf h).getD (t + 1) ∅ := by
      intro hcontra
      have : σ • ({a} : Finset (Fin (m + 1))) ∈ (partitionsOf h).getD (t + 1) ∅ := by simpa
      rw [← hfix (t + 1) hk.1, smul_mem_smul_finset_iff] at this
      exact hk.2 this
    have hσ_xy : {σ a} = X ∨ {σ a} = Y := by
      by_contra hnot; push Not at hnot
      exact hσ_out (hstep ▸
        mem_insert_of_mem (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hσ_in⟩⟩))
    have hne_other : ∀ (Z : Finset (Fin (m + 1))), Z ∈ (partitionsOf h).getD t ∅ →
        Disjoint {a} Z → ({a} ∪ Z) ∈ (partitionsOf h).getD (t + 1) ∅ → 2 ≤ Z.card := by
      intro Z hZ hdisjZ hmemZ
      have hpos : 1 ≤ Z.card := (part_mem_nonempty h t (by omega) Z hZ).card_pos
      by_contra hlt
      have hZ1 : Z.card = 1 := by omega
      have hcard2 : ({a} ∪ Z).card = 2 := by rw [card_union_of_disjoint hdisjZ, card_singleton, hZ1]
      have hC2 : {a} ∪ Z ∈ blocksOfCard 2 (partitionsOf h) := by
        rw [blocksOfCard, mem_filter]
        exact ⟨(mem_blockUnion_iff h _).mpr ⟨t + 1, hk.1, hmemZ⟩, hcard2⟩
      exact hno ({a} ∪ Z) hC2 (mem_union_left Z (mem_singleton_self a))
    rcases ha_xy with h1 | h1 <;> rcases hσ_xy with h2 | h2
    · exact singleton_inj.mp (h2.trans h1.symm)
    · have hY2 := hne_other Y hY (h1 ▸ hdisj) (h1 ▸ (hstep ▸ mem_insert_self _ _))
      have hcard := congrArg Finset.card h2; rw [card_singleton] at hcard; omega
    · have hX2 := hne_other X hX (h1 ▸ hdisj.symm)
        (by rw [union_comm, h1]; exact hstep ▸ mem_insert_self _ _)
      have hcard := congrArg Finset.card h2; rw [card_singleton] at hcard; omega
    · exact singleton_inj.mp (h2.trans h1.symm)
  · rintro ⟨hfixC, hfixA⟩ t ht
    have hsub : σ • (partitionsOf h).getD t ∅ ⊆ (partitionsOf h).getD t ∅ := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_smul_finset.mp hB
      have hAU : A ∈ blockUnion (partitionsOf h) := (mem_blockUnion_iff h A).mpr ⟨t, ht, hA⟩
      have hApos : 1 ≤ A.card := (part_mem_nonempty h t ht A hA).card_pos
      by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp hA1
        by_cases hC : ∃ C ∈ blocksOfCard 2 (partitionsOf h), a ∈ C
        · obtain ⟨C, hCmem, haC⟩ := hC
          obtain ⟨u, v, huv, hCuv⟩ := card_eq_two.mp (mem_filter.mp hCmem).2
          have hσaC : σ a ∈ C := by rw [← hfixC C hCmem]; exact smul_mem_smul_finset haC
          have hiff := singleton_mem_iff_of_cherry h hCmem huv hCuv t ht
          rw [hCuv, mem_insert, mem_singleton] at haC hσaC
          have hsmul : σ • ({a} : Finset (Fin (m + 1))) = {σ a} := by simp
          rw [hsmul]
          rcases haC with rfl | rfl <;> rcases hσaC with hσa | hσa <;> rw [hσa]
          · exact hA
          · exact hiff.mp hA
          · exact hiff.mpr hA
          · exact hA
        · push Not at hC
          have : σ • ({a} : Finset (Fin (m + 1))) = {a} := by simp [hfixA a hC]
          rwa [this]
      · have hA2 : 2 ≤ A.card := by omega
        have hσA : σ • A = A := by
          apply eq_of_subset_of_card_le _ (by rw [card_smul_finset])
          intro x hx
          obtain ⟨a, haA, rfl⟩ := mem_smul_finset.mp hx
          by_cases hC : ∃ C ∈ blocksOfCard 2 (partitionsOf h), a ∈ C
          · obtain ⟨C, hCmem, haC⟩ := hC
            have hCsub : C ⊆ A := by
              rcases blockUnion_laminar h (mem_filter.mp hCmem).1 hAU with hd | hsub | hsub
              · exact absurd haA (disjoint_left.mp hd haC)
              · exact hsub
              · exact (eq_of_subset_of_card_le hsub
                  (by rw [(mem_filter.mp hCmem).2]; exact hA2)).symm.subset
            have : σ a ∈ C := by rw [← hfixC C hCmem]; exact smul_mem_smul_finset haC
            exact hCsub this
          · push Not at hC
            change σ a ∈ A
            rwa [hfixA a hC]
        rwa [hσA]
    exact eq_of_subset_of_card_le hsub (by rw [card_smul_finset])

private noncomputable def cherryFst {m : ℕ} (h : RankedHistory (m + 1))
    (C : blocksOfCard 2 (partitionsOf h)) : Fin (m + 1) :=
  Classical.choose (card_eq_two.mp (mem_filter.mp C.2).2)

private noncomputable def cherrySnd {m : ℕ} (h : RankedHistory (m + 1))
    (C : blocksOfCard 2 (partitionsOf h)) : Fin (m + 1) :=
  Classical.choose (Classical.choose_spec (card_eq_two.mp (mem_filter.mp C.2).2))

private lemma cherry_spec {m : ℕ} (h : RankedHistory (m + 1))
    (C : blocksOfCard 2 (partitionsOf h)) :
    cherryFst h C ≠ cherrySnd h C ∧ C.1 = {cherryFst h C, cherrySnd h C} :=
  Classical.choose_spec (Classical.choose_spec (card_eq_two.mp (mem_filter.mp C.2).2))

private noncomputable def cherrySwapFun {m : ℕ} (h : RankedHistory (m + 1))
    (f : blocksOfCard 2 (partitionsOf h) → Bool) (a : Fin (m + 1)) : Fin (m + 1) := by
  classical
  exact if hex : ∃ C : blocksOfCard 2 (partitionsOf h), a ∈ C.1 then
    let C := Classical.choose hex
    if f C then a else if a = cherryFst h C then cherrySnd h C else cherryFst h C
  else a

private lemma cherrySwapFun_on_cherry {m : ℕ} (h : RankedHistory (m + 1))
    (f : blocksOfCard 2 (partitionsOf h) → Bool)
    (C : blocksOfCard 2 (partitionsOf h)) (a : Fin (m + 1)) (ha : a ∈ C.1) :
    cherrySwapFun h f a =
      if f C then a else if a = cherryFst h C then cherrySnd h C else cherryFst h C := by
  classical
  unfold cherrySwapFun
  have hex : ∃ C' : blocksOfCard 2 (partitionsOf h), a ∈ C'.1 := ⟨C, ha⟩
  rw [dite_eq_left hex]
  have heq : Classical.choose hex = C := by
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp
      (blocksOfCard_pairwiseDisjoint h (Classical.choose hex).2 C.2 hne)
      (Classical.choose_spec hex) ha
  rw [heq]

private lemma cherrySwapFun_involutive {m : ℕ} (h : RankedHistory (m + 1))
    (f : blocksOfCard 2 (partitionsOf h) → Bool) :
    Function.Involutive (cherrySwapFun h f) := by
  classical
  intro a
  by_cases hex : ∃ C : blocksOfCard 2 (partitionsOf h), a ∈ C.1
  · obtain ⟨C, haC⟩ := hex
    rw [cherrySwapFun_on_cherry h f C a haC]
    have hspec := cherry_spec h C
    have ha_cases : a = cherryFst h C ∨ a = cherrySnd h C := by
      rwa [hspec.2, mem_insert, mem_singleton] at haC
    by_cases hf : f C = true
    · simp only [hf, ↓reduceIte]
      rw [cherrySwapFun_on_cherry h f C a haC, ite_eq_left hf]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases ha_cases with rfl | rfl
      · simp only [↓reduceIte]
        rw [cherrySwapFun_on_cherry h f C (cherrySnd h C)
          (hspec.2 ▸ mem_insert_of_mem (mem_singleton_self _)),
          ite_eq_right hf, ite_eq_right hspec.1.symm]
      · simp only [hspec.1.symm, ↓reduceIte]
        rw [cherrySwapFun_on_cherry h f C (cherryFst h C)
          (hspec.2 ▸ mem_insert_self _ _), ite_eq_right hf, ite_eq_left rfl]
  · unfold cherrySwapFun
    rw [dite_eq_right hex, dite_eq_right hex]

private noncomputable def cherrySwapPerm {m : ℕ} (h : RankedHistory (m + 1))
    (f : blocksOfCard 2 (partitionsOf h) → Bool) : Equiv.Perm (Fin (m + 1)) :=
  ⟨cherrySwapFun h f, cherrySwapFun h f,
    cherrySwapFun_involutive h f, cherrySwapFun_involutive h f⟩

private lemma cherrySwapPerm_apply {m : ℕ} (h : RankedHistory (m + 1))
    (f : blocksOfCard 2 (partitionsOf h) → Bool) (a : Fin (m + 1)) :
    cherrySwapPerm h f a = cherrySwapFun h f a := by
  simp only [cherrySwapPerm]
  rfl

private lemma card_stab_eq_two_pow_cherries {m : ℕ} (hm : 0 < m) (h : RankedHistory (m + 1)) :
    (univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
      (partitionsOf h).map (σ • ·) = partitionsOf h).card = 2 ^ h.cherries := by
  classical
  let C2 := blocksOfCard 2 (partitionsOf h)
  have hcard_fn : Fintype.card (C2 → Bool) = 2 ^ h.cherries := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; rfl
  rw [← hcard_fn, ← Finset.card_univ]
  symm
  refine card_bij (fun f _ => cherrySwapPerm h f) ?_ ?_ ?_
  · intro f _
    rw [mem_filter]
    refine ⟨mem_univ _, (mem_stab_iff hm h (cherrySwapPerm h f)).mpr ⟨?_, ?_⟩⟩
    · intro C hC
      ext x
      simp only [mem_smul_finset]
      have hCeq : C = {cherryFst h ⟨C, hC⟩, cherrySnd h ⟨C, hC⟩} := (cherry_spec h ⟨C, hC⟩).2
      have hfst_mem : cherryFst h ⟨C, hC⟩ ∈ C := by
        have : cherryFst h ⟨C, hC⟩ ∈ ({cherryFst h ⟨C, hC⟩, cherrySnd h ⟨C, hC⟩} : Finset _) := by
          simp
        rwa [← hCeq] at this
      have hsnd_mem : cherrySnd h ⟨C, hC⟩ ∈ C := by
        have : cherrySnd h ⟨C, hC⟩ ∈ ({cherryFst h ⟨C, hC⟩, cherrySnd h ⟨C, hC⟩} : Finset _) := by
          simp
        rwa [← hCeq] at this
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Equiv.Perm.smul_def, cherrySwapPerm_apply, cherrySwapFun_on_cherry h f ⟨C, hC⟩ a ha]
        split_ifs
        · exact ha
        · exact hsnd_mem
        · exact hfst_mem
      · intro hx
        refine ⟨cherrySwapFun h f x, ?_, ?_⟩
        · rw [cherrySwapFun_on_cherry h f ⟨C, hC⟩ x hx]
          split_ifs
          · exact hx
          · exact hsnd_mem
          · exact hfst_mem
        · rw [Equiv.Perm.smul_def, cherrySwapPerm_apply]
          exact cherrySwapFun_involutive h f x
    · intro a hno
      rw [cherrySwapPerm_apply]
      unfold cherrySwapFun
      have hnot : ¬ ∃ C : blocksOfCard 2 (partitionsOf h), a ∈ C.1 :=
        fun ⟨C, ha⟩ => hno C.1 C.2 ha
      rw [dite_eq_right hnot]
  · intro f1 _ f2 _ heq
    funext C
    have hspec := cherry_spec h C
    have h1 : cherrySwapFun h f1 (cherryFst h C) = cherrySwapFun h f2 (cherryFst h C) := by
      simpa only [cherrySwapPerm_apply] using Equiv.congr_fun heq (cherryFst h C)
    rw [cherrySwapFun_on_cherry h f1 C (cherryFst h C) (hspec.2 ▸ mem_insert_self _ _),
      cherrySwapFun_on_cherry h f2 C (cherryFst h C) (hspec.2 ▸ mem_insert_self _ _)] at h1
    simp only [↓reduceIte] at h1
    cases hf1 : f1 C <;> cases hf2 : f2 C
    · rfl
    · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h1; exact absurd h1.symm hspec.1
    · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h1; exact absurd h1 hspec.1
    · rfl
  · intro σ hσ
    rw [mem_filter] at hσ
    obtain ⟨hfixC, hfixA⟩ := (mem_stab_iff hm h σ).mp hσ.2
    let f : C2 → Bool := fun C => decide (σ (cherryFst h C) = cherryFst h C)
    refine ⟨f, mem_univ f, ?_⟩
    apply Equiv.ext
    intro a
    rw [cherrySwapPerm_apply]
    by_cases hex : ∃ C : C2, a ∈ C.1
    · obtain ⟨C, haC⟩ := hex
      have hspec := cherry_spec h C
      rw [cherrySwapFun_on_cherry h f C a haC]
      have hσ_mem : ∀ u ∈ C.1, σ u ∈ C.1 := fun u hu => by
        rw [← hfixC C.1 C.2]; exact smul_mem_smul_finset hu
      have hσ_fst : σ (cherryFst h C) = cherryFst h C ∨ σ (cherryFst h C) = cherrySnd h C := by
        have := hσ_mem (cherryFst h C) (hspec.2 ▸ mem_insert_self _ _)
        rwa [hspec.2, mem_insert, mem_singleton] at this
      have hσ_snd : σ (cherrySnd h C) = cherryFst h C ∨ σ (cherrySnd h C) = cherrySnd h C := by
        have := hσ_mem (cherrySnd h C) (hspec.2 ▸ mem_insert_of_mem (mem_singleton_self _))
        rwa [hspec.2, mem_insert, mem_singleton] at this
      have ha_cases : a = cherryFst h C ∨ a = cherrySnd h C := by
        rwa [hspec.2, mem_insert, mem_singleton] at haC
      by_cases hfeq : σ (cherryFst h C) = cherryFst h C
      · have hfC : f C = true := by simp [f, hfeq]
        rw [ite_eq_left hfC]
        rcases ha_cases with rfl | rfl
        · exact hfeq.symm
        · rcases hσ_snd with h2 | h2
          · exact absurd (σ.injective (h2.trans hfeq.symm)) hspec.1.symm
          · exact h2.symm
      · have hfC : f C = false := by simp [f, hfeq]
        rw [ite_eq_right (by simp [hfC])]
        have hσf : σ (cherryFst h C) = cherrySnd h C := hσ_fst.resolve_left hfeq
        rcases ha_cases with rfl | rfl
        · rw [ite_eq_left rfl, hσf]
        · rw [ite_eq_right hspec.1.symm]
          rcases hσ_snd with h2 | h2
          · exact h2.symm
          · exact absurd (σ.injective (h2.trans hσf.symm)) hspec.1.symm
    · unfold cherrySwapFun
      rw [dite_eq_right hex]
      exact (hfixA a (fun C hC ha => hex ⟨⟨C, hC⟩, ha⟩)).symm

private lemma card_fiber_fMatrix_mul_two_pow {m : ℕ} (hm : 0 < m) (h : RankedHistory (m + 1)) :
    (univ.filter fun h' : RankedHistory (m + 1) => h'.fMatrix = h.fMatrix).card * 2 ^ h.cherries =
      (m + 1).factorial := by
  classical
  let act (σ : Equiv.Perm (Fin (m + 1))) : RankedHistory (m + 1) :=
    Classical.choose (exists_relabel σ h)
  have hact (σ : Equiv.Perm (Fin (m + 1))) :
      partitionsOf (act σ) = (partitionsOf h).map (σ • ·) :=
    Classical.choose_spec (exists_relabel σ h)
  let F := univ.filter fun h' : RankedHistory (m + 1) => h'.fMatrix = h.fMatrix
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))), act σ ∈ F := by
    intro σ _
    rw [mem_filter]
    refine ⟨mem_univ _, (RankedHistory.fMatrix_eq_fMatrix_iff _ _).mpr ⟨σ⁻¹, ?_⟩⟩
    rw [hact σ, List.map_map]
    convert List.map_id (partitionsOf h) using 1
    apply List.map_congr_left
    intro P _
    simp
  have hfib : ∀ h' ∈ F,
      (univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => act σ = h').card = 2 ^ h.cherries := by
    intro h' hh'
    rw [mem_filter] at hh'
    obtain ⟨τ, hτ⟩ := (RankedHistory.fMatrix_eq_fMatrix_iff h h').mp hh'.2.symm
    rw [← card_stab_eq_two_pow_cherries hm h]
    refine card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      have h1 : (partitionsOf h).map (σ • ·) = (partitionsOf h).map (τ • ·) := by
        rw [← hact σ, hσ.2, hτ]
      have h2 := congrArg (List.map (τ⁻¹ • ·)) h1
      simp only [List.map_map] at h2
      have hL : List.map ((τ⁻¹ • ·) ∘ (σ • ·)) (partitionsOf h) =
          (partitionsOf h).map ((τ⁻¹ * σ) • ·) := by
        apply List.map_congr_left; intro P _; simp [mul_smul]
      have hR : List.map ((τ⁻¹ • ·) ∘ (τ • ·)) (partitionsOf h) = partitionsOf h := by
        convert List.map_id (partitionsOf h) using 1
        apply List.map_congr_left; intro P _; simp
      rw [hL, hR] at h2
      exact h2
    · intro σ1 _ σ2 _ heq; exact mul_left_cancel heq
    · intro ρ hρ
      rw [mem_filter] at hρ
      refine ⟨τ * ρ, ?_, by simp⟩
      rw [mem_filter]
      refine ⟨mem_univ _, partitionsOf_injective ?_⟩
      rw [hact (τ * ρ), ← hτ]
      have h1 : (partitionsOf h).map ((τ * ρ) • ·) =
          ((partitionsOf h).map (ρ • ·)).map (τ • ·) := by
        rw [List.map_map]
        apply List.map_congr_left; intro P _; simp [mul_smul]
      rw [h1, hρ.2]
  have hcard_perm : (univ : Finset (Equiv.Perm (Fin (m + 1)))).card = (m + 1).factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_perm, card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfib, sum_const, smul_eq_mul]

private lemma cherries_le_of_pos {m : ℕ} (hm : 0 < m) (h : RankedHistory (m + 1)) :
    h.cherries ≤ m := by
  have h2 : 2 * h.cherries ≤ m + 1 := by
    have hdisj : ((blocksOfCard 2 (partitionsOf h)) : Set _).PairwiseDisjoint id :=
      fun A hA B hB hne => blocksOfCard_pairwiseDisjoint h hA hB hne
    have hle : ((blocksOfCard 2 (partitionsOf h)).biUnion id).card ≤
        (univ : Finset (Fin (m + 1))).card := card_le_card (subset_univ _)
    rw [card_biUnion hdisj, card_univ, Fintype.card_fin] at hle
    have hcard2 : ∀ C ∈ blocksOfCard 2 (partitionsOf h), C.card = 2 :=
      fun C hC => (mem_filter.mp hC).2
    have hsum : ∑ C ∈ blocksOfCard 2 (partitionsOf h), C.card = 2 * h.cherries := by
      rw [sum_congr rfl hcard2, sum_const, smul_eq_mul, mul_comm]
      rfl
    simpa [hsum] using hle
  omega

/-- **Joint cherry–pitchfork probability** (Disanto and Wiehe, Proposition 4(ii)). For $m\ge 1$
and $k,j\ge 0$, let $a_{k,j}$ be the coefficient of $x^kv^j$ in the unweighted shape polynomial
$P_m(x,v)$. Under random joining on $m+1$ leaves, for cherry count $C$ and pitchfork count $R$,

$$
\Pr(C=k,\ R=j)=a_{k,j}\,\frac{2^{m-k}}{m!}.
$$

The coefficient counts shapes and the factor is the mass of each shape with $k$ cherries.
Unattainable pairs have coefficient zero (in particular, for $k>m$, where natural subtraction
in the exponent is truncated). Equivalently, with the source's fixed-size term
$Y_m(x,v,z)=z^mP_m(x,v)/m!$, this is the coefficient of $x^kv^j$ in $Y_m(x/2,v,2)$. -/
public theorem randomJoining_joint_eq_coeff (m k j : ℕ) (hm : 0 < m) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) |
      h.cherries = k ∧ h.pitchforks = j}).toReal =
        (((jointPolynomial m).coeff (markDegrees k j) : ℚ) : ℝ) *
          (2 : ℝ) ^ (m - k) / m.factorial := by
  classical
  rw [randomJoining_jointMass, coeff_jointPolynomial, jointMass]
  -- Count histories with (cherries, pitchforks) = (k, j) fiberwise over markedKey
  let H := univ.filter fun h : RankedHistory (m + 1) => h.cherries = k ∧ h.pitchforks = j
  let S := (univ.image (markedKey (n := m + 1))).filter fun t => t.2 = (k, j)
  have hmaps : ∀ h ∈ H, markedKey h ∈ S := by
    intro h hh
    rw [mem_filter] at hh ⊢
    exact ⟨mem_image_of_mem _ (mem_univ h), Prod.ext hh.2.1 hh.2.2⟩
  have hfib : ∀ t ∈ S, (H.filter fun h => markedKey h = t).card * 2 ^ k = (m + 1).factorial := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨h0, -, rfl⟩ := mem_image.mp ht.1
    have hk : h0.cherries = k := congrArg Prod.fst ht.2
    have hfilter_eq : (H.filter fun h => markedKey h = markedKey h0) =
        univ.filter fun h => h.fMatrix = h0.fMatrix := by
      ext h
      simp only [H, mem_filter, mem_univ, true_and]
      constructor
      · exact fun ⟨_, hmk⟩ => congrArg Prod.fst hmk
      · intro hf
        have hmk : markedKey h = markedKey h0 :=
          (markedKey_eq_iff h h0).mpr ((RankedHistory.rankedTreeShape_eq_iff h h0).mpr
            ((RankedHistory.fMatrix_eq_fMatrix_iff h h0).mp hf))
        refine ⟨?_, hmk⟩
        have h2 := congrArg Prod.snd hmk
        rw [ht.2] at h2
        exact Prod.mk.inj h2
    rw [hfilter_eq, ← hk]
    exact card_fiber_fMatrix_mul_two_pow hm h0
  have hcount : H.card * 2 ^ k = jointCount m k j * (m + 1).factorial := by
    rw [card_eq_sum_card_fiberwise hmaps, sum_mul, sum_congr rfl hfib, sum_const, smul_eq_mul]
    rfl
  by_cases hkm : k ≤ m
  · have hHtot : Fintype.card (RankedHistory (m + 1)) * 2 ^ m =
        (m + 1).factorial * m.factorial := by
      have := card_rankedHistory_mul_two_pow (m + 1)
      simpa using this
    have hHpos : (0 : ℝ) < (Fintype.card (RankedHistory (m + 1)) : ℝ) := by
      have hpos : 0 < Fintype.card (RankedHistory (m + 1)) := by
        have : 0 < (m + 1).factorial * m.factorial :=
          mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have : 0 < Fintype.card (RankedHistory (m + 1)) * 2 ^ m := hHtot ▸ this
        exact Nat.pos_of_mul_pos_right this
      exact_mod_cast hpos
    have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcountR : (H.card : ℝ) * (2 : ℝ) ^ k =
        (jointCount m k j : ℝ) * ((m + 1).factorial : ℝ) := by exact_mod_cast hcount
    have hHtotR : (Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ m =
        ((m + 1).factorial : ℝ) * (m.factorial : ℝ) := by exact_mod_cast hHtot
    have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    push_cast
    rw [div_eq_div_iff hHpos.ne' hmfac_pos.ne']
    have hmul : (H.card : ℝ) * (m.factorial : ℝ) * (2 : ℝ) ^ k =
        (jointCount m k j : ℝ) * (2 : ℝ) ^ (m - k) *
          (Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ k := by
      calc (H.card : ℝ) * (m.factorial : ℝ) * (2 : ℝ) ^ k
          = ((H.card : ℝ) * (2 : ℝ) ^ k) * (m.factorial : ℝ) := by ring
        _ = (jointCount m k j : ℝ) * (((m + 1).factorial : ℝ) * (m.factorial : ℝ)) := by
            rw [hcountR]; ring
        _ = (jointCount m k j : ℝ) *
              ((Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ m) := by rw [← hHtotR]
        _ = (jointCount m k j : ℝ) *
              ((Fintype.card (RankedHistory (m + 1)) : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k))) := by
            rw [← hpow]
        _ = (jointCount m k j : ℝ) * (2 : ℝ) ^ (m - k) *
              (Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ k := by ring
    exact mul_right_cancel₀ h2k_pos.ne' hmul
  · have hH0 : H.card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro h _ hh
      have := cherries_le_of_pos hm h
      omega
    have hJ0 : jointCount m k j = 0 := by
      rw [hH0, zero_mul] at hcount
      exact (Nat.mul_eq_zero.mp hcount.symm).resolve_right (Nat.factorial_pos _).ne'
    have hH_eq : (univ.filter fun h : RankedHistory (m + 1) =>
        h.cherries = k ∧ h.pitchforks = j) = H := rfl
    rw [hH_eq, hH0, hJ0]
    simp

end Probability

end WantedExt.Biology.RankedTreePitchforksWanted
