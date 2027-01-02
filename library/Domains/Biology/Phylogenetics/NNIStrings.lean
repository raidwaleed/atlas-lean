/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIDistanceSplits

/-!
# Counting exchanges on strings of clusters

Restrict the triangular matching from an arbitrary NNI path to two equally large
families of clusters. When the off-diagonal blocks are constant and symmetric, each
such block contributes at most one pair, and diagonal pairs give an independent set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem restrict_matching {T U : UnrootedBinaryTree X} {a : X} {K : ℕ}
    (h : NNIDistanceAtMost T U K) {P Q : Finset (Finset X)}
    (hp : P ⊆ clusterSet T a \ clusterSet U a) (hq : Q ⊆ clusterSet U a \ clusterSet T a)
    (he : P.card = Q.card) :
    ∃ (M : Finset (Finset X)) (f : Finset X → Finset X) (t : Finset X → ℕ),
      M ⊆ P ∧ (∀ p ∈ M, f p ∈ Q ∧ ¬ Laminar2 (f p) p) ∧ Set.InjOn t M ∧
      (∀ p ∈ M, ∀ q ∈ M, t p < t q → Laminar2 (f p) q) ∧ 2 * P.card ≤ K + M.card := by
  classical
  obtain ⟨R, f, t, hR, hf, hi, ht, ho, hcard⟩ := triangular_of_nniDistanceAtMost h a
  let M := (R ∩ P).filter fun p => f p ∈ Q
  have hm : M ⊆ R ∩ P := filter_subset _ _
  have mr : M ⊆ R := hm.trans inter_subset_left
  refine ⟨M, f, t, hm.trans inter_subset_right,
    fun p hpm => ⟨(mem_filter.mp hpm).2, (hf p (mr hpm)).2⟩, ht.mono mr,
    fun p hpm q hqm => ho p (mr hpm) q (mr hqm), ?_⟩
  have h1 := card_le_card (sdiff_subset_sdiff hR (Subset.refl P))
  rw [card_sdiff_of_subset hp] at h1
  have h2 : ((R ∩ P) \ M).card ≤ ((clusterSet U a \ clusterSet T a) \ Q).card := by
    refine card_le_card_of_injOn f ?_ (hi.mono (sdiff_subset.trans inter_subset_left))
    intro p hpm
    obtain ⟨hpr, hn⟩ := mem_sdiff.mp hpm
    exact mem_sdiff.mpr ⟨(hf p (mem_inter.mp hpr).1).1,
      fun hfp => hn (mem_filter.mpr ⟨hpr, hfp⟩)⟩
  rw [card_sdiff_of_subset hq, card_sdiff_of_subset hm] at h2
  have h3 := card_sdiff_add_card_inter R P
  have h4 := card_sdiff_add_card_inter (clusterSet T a) (clusterSet U a)
  have h5 := card_sdiff_add_card_inter (clusterSet U a) (clusterSet T a)
  rw [inter_comm] at h5
  have h6 := card_clusterSet_eq T U a
  have h7 := card_le_card hp
  omega

-- A family of strings, with a crossing graph constant on each off-diagonal rectangle.
theorem independent_of_strings {T U : UnrootedBinaryTree X} {a : X} {K N B : ℕ}
    {E : List (ℕ × ℕ)} (h : NNIDistanceAtMost T U K)
    (hv : ∀ e ∈ E, e.1 ≠ e.2) (hs : ∀ e ∈ E, e.swap ∈ E)
    (P Q : ℕ × ℕ → Finset X) (s : Finset (ℕ × ℕ)) (hsz : s = range N ×ˢ range B)
    (hp : ∀ x ∈ s, P x ∈ clusterSet T a \ clusterSet U a)
    (hq : ∀ x ∈ s, Q x ∈ clusterSet U a \ clusterSet T a)
    (ip : Set.InjOn P s) (iq : Set.InjOn Q s)
    (cross : ∀ x ∈ s, ∀ y ∈ s, x.1 ≠ y.1 →
      (¬ Laminar2 (Q y) (P x) ↔ (x.1, y.1) ∈ E)) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i < N) ∧ (∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I)) ∧
      2 * (N * B) ≤ K + (I.card * B + N * N) := by
  classical
  have psub : s.image P ⊆ clusterSet T a \ clusterSet U a := by
    intro p hpm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hpm
    exact hp x hx
  have qsub : s.image Q ⊆ clusterSet U a \ clusterSet T a := by
    intro p hpm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hpm
    exact hq x hx
  obtain ⟨M, f, t, hm, hf, ht, ho, hcard⟩ :=
    restrict_matching h psub qsub (by rw [card_image_of_injOn ip, card_image_of_injOn iq])
  rw [card_image_of_injOn ip, hsz, card_product, card_range, card_range] at hcard
  have hxy : ∀ p ∈ M, ∃ x y, x ∈ s ∧ y ∈ s ∧ P x = p ∧ Q y = f p := by
    intro p hpm
    obtain ⟨x, hx, hxp⟩ := mem_image.mp (hm hpm)
    obtain ⟨y, hy, hyp⟩ := mem_image.mp (hf p hpm).1
    exact ⟨x, y, hx, hy, hxp, hyp⟩
  choose! x y hxy using hxy
  have bounds : ∀ p ∈ M, (x p).1 < N ∧ (x p).2 < B ∧ (y p).1 < N := by
    intro p hpm
    obtain ⟨hx, hy, -⟩ := hxy p hpm
    simp only [hsz, mem_product, mem_range] at hx hy
    exact ⟨hx.1, hx.2, hy.1⟩
  have ordered : ∀ p ∈ M, ∀ q ∈ M, t p < t q → ((x q).1, (y p).1) ∉ E := by
    intro p hpm q hqm hlt he
    have hc := (cross _ (hxy q hqm).1 _ (hxy p hpm).2.1 (hv _ he)).mpr he
    rw [(hxy q hqm).2.2.1, (hxy p hpm).2.2.2] at hc
    exact hc (ho p hpm q hqm hlt)
  let diag := M.filter fun p => (x p).1 = (y p).1
  let off := M.filter fun p => ¬ (x p).1 = (y p).1
  let I := diag.image fun p => (x p).1
  refine ⟨I, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hpm, rfl⟩ := mem_image.mp hi
    exact (bounds _ (mem_filter.mp hpm).1).1
  · rintro ⟨i, j⟩ he ⟨hi, hj⟩
    obtain ⟨p, hpm, rfl⟩ := mem_image.mp hi
    obtain ⟨q, hqm, rfl⟩ := mem_image.mp hj
    obtain ⟨hp', ep⟩ := mem_filter.mp hpm
    obtain ⟨hq', eq⟩ := mem_filter.mp hqm
    rcases lt_trichotomy (t p) (t q) with hl | hl | hl
    · exact ordered p hp' q hq' hl (by rw [← ep]; exact hs _ he)
    · have hpq := ht hp' hq' hl
      exact hv _ he (congrArg (fun r => (x r).1) hpq)
    · exact ordered q hq' p hp' hl (by rw [← eq]; exact he)
  · have hd : diag.card ≤ (I ×ˢ range B).card := by
      refine card_le_card_of_injOn x ?_ ?_
      · intro p hp'
        exact mem_product.mpr ⟨mem_image_of_mem _ hp',
          mem_range.mpr (bounds _ (mem_filter.mp hp').1).2.1⟩
      · intro p hp' q hq' he
        rw [← (hxy _ (mem_filter.mp hp').1).2.2.1, ← (hxy _ (mem_filter.mp hq').1).2.2.1, he]
    have edge : ∀ p ∈ off, ((x p).1, (y p).1) ∈ E := by
      intro p hp'
      obtain ⟨hpm, hn⟩ := mem_filter.mp hp'
      obtain ⟨hx, hy, hx', hy'⟩ := hxy p hpm
      apply (cross _ hx _ hy hn).mp
      rw [hx', hy']
      exact (hf _ hpm).2
    have hb : off.card ≤ (range N ×ˢ range N).card := by
      refine card_le_card_of_injOn (fun p => ((x p).1, (y p).1)) ?_ ?_
      · intro p hp'
        have b := bounds _ (mem_filter.mp hp').1
        exact mem_product.mpr ⟨mem_range.mpr b.1, mem_range.mpr b.2.2⟩
      · intro p hp' q hq' he
        obtain ⟨ex, -⟩ := Prod.mk.inj he
        have hpm := (mem_filter.mp hp').1
        have hqm := (mem_filter.mp hq').1
        apply ht hpm hqm
        exact le_antisymm (le_of_not_gt fun hl => ordered q hqm p hpm hl (ex.symm ▸ edge q hq'))
          (le_of_not_gt fun hl => ordered p hpm q hqm hl (ex ▸ edge p hp'))
    rw [card_product, card_range] at hd
    rw [card_product, card_range] at hb
    have he : diag.card + off.card = M.card := card_filter_add_card_filter_not _
    omega

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
