/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RFDistancesRearrangements

/-!
# NNI steps and clusters

One nni step removes one cluster and adds one incompatible cluster
(`exists_exchange_of_isNNIStep`); conversely two trees whose clusters differ in this way are one nni
step apart (`isNNIStep_of_exchange`). Following the position of each cluster along a path gives a
triangular matching between the clusters of the first tree missing from the second and the
clusters of the second missing from the first (`triangular_of_nniDistanceAtMost`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {X : Type} [Fintype X] [DecidableEq X]

/- Two finite sets are nested or disjoint. -/
def Laminar2 (C D : Finset X) : Prop := C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

omit [Fintype X] [DecidableEq X] in
private theorem Laminar2.symm {C D : Finset X} (h : Laminar2 C D) : Laminar2 D C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/- All trees on the same taxa have the same number of clusters seen from `a`. -/
theorem card_clusterSet_eq (T U : UnrootedBinaryTree X) (a : X) :
    (clusterSet T a).card = (clusterSet U a).card := by
  have h1 := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T a)
  have h2 := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet U a)
  omega

/- Two finite sets of the same size whose symmetric difference has two elements differ by one
removed and one added element. -/
private theorem exchange_of_card_symmDiff {α : Type} [DecidableEq α] {A B : Finset α}
    (hc : A.card = B.card) (hd : (A ∆ B).card = 2) :
    ∃ C ∈ A, ∃ C' ∉ A, B = insert C' (A.erase C) := by
  have hsplit : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx hx' => by
      simp only [Finset.mem_sdiff] at hx hx'; tauto
  have hab : (A \ B).card = (B \ A).card := by
    have e1 := Finset.card_sdiff_add_card_inter A B
    have e2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at e2
    omega
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨C', hC'⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
  have hCA : C ∈ A ∧ C ∉ B := Finset.mem_sdiff.mp (hC ▸ Finset.mem_singleton_self C)
  have hC'B : C' ∈ B ∧ C' ∉ A := Finset.mem_sdiff.mp (hC' ▸ Finset.mem_singleton_self C')
  refine ⟨C, hCA.1, C', hC'B.2, ?_⟩
  ext D
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hD
    by_cases hDA : D ∈ A
    · exact Or.inr ⟨fun h => hCA.2 (h ▸ hD), hDA⟩
    · have : D ∈ B \ A := Finset.mem_sdiff.mpr ⟨hD, hDA⟩
      rw [hC'] at this
      exact Or.inl (Finset.mem_singleton.mp this)
  · rintro (rfl | ⟨hne, hDA⟩)
    · exact hC'B.1
    · by_contra hDB
      have : D ∈ A \ B := Finset.mem_sdiff.mpr ⟨hDA, hDB⟩
      rw [hC] at this
      exact hne (Finset.mem_singleton.mp this)

/- The clusters of a tree are pairwise nested or disjoint. -/
theorem laminar_of_mem (T : UnrootedBinaryTree X) (a : X) {C D : Finset X}
    (hC : C ∈ clusterSet T a) (hD : D ∈ clusterSet T a) : Laminar2 C D :=
  (isBinaryHierarchy_clusterSet T a).2.2.2.1 C hC D hD

/- A binary hierarchy cannot be enlarged: a nonempty subset of the taxa nested or disjoint with
every cluster of `T` is a cluster of `T`. -/
private theorem mem_of_laminar (T : UnrootedBinaryTree X) (a : X) {C : Finset X}
    (hne : C.Nonempty) (hsub : C ⊆ Finset.univ.erase a)
    (hl : ∀ D ∈ clusterSet T a, Laminar2 C D) : C ∈ clusterSet T a := by
  by_contra hC
  have hH := isBinaryHierarchy_clusterSet T a
  generalize hHdef : clusterSet T a = H at hC hl hH
  have hS : (Finset.univ.erase a).Nonempty := hne.mono hsub
  have hF : ∀ D ∈ insert C H, D.Nonempty ∧ D ⊆ Finset.univ.erase a := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨hne, hsub⟩
    · exact hH.2.1 D hD
  have hlam : ∀ D ∈ insert C H, ∀ E ∈ insert C H, D ⊆ E ∨ E ⊆ D ∨ Disjoint D E := by
    intro D hD E hE
    rcases Finset.mem_insert.mp hD with hDC | hD'
    · rcases Finset.mem_insert.mp hE with hEC | hE'
      · exact Or.inl (by rw [hDC, hEC])
      · exact hDC ▸ hl E hE'
    · rcases Finset.mem_insert.mp hE with hEC | hE'
      · exact hEC ▸ (hl D hD').symm
      · exact hH.2.2.2.1 D hD' E hE'
  obtain ⟨H', hH', hsup⟩ := exists_isBinaryHierarchy_superset hS hF hlam
  have h1 := IsBinaryHierarchy.card_add_one hH
  have h2 := IsBinaryHierarchy.card_add_one hH'
  have h3 := Finset.card_le_card hsup
  have h4 : (insert C H).card = H.card + 1 := Finset.card_insert_of_notMem hC
  omega

/- **One nni step exchanges two incompatible clusters**: it removes one cluster `C` of `T`
and adds a cluster `C'` that `T` lacks, and `C` and `C'` are neither nested nor disjoint. -/
private theorem exists_exchange_of_isNNIStep {T U : UnrootedBinaryTree X}
    (h : NNIDistance.IsNNIStep T U)
    (a : X) : ∃ C ∈ clusterSet T a, ∃ C' ∉ clusterSet T a,
      clusterSet U a = insert C' ((clusterSet T a).erase C) ∧ ¬ Laminar2 C' C := by
  obtain ⟨C, hC, C', hC', hU⟩ := exchange_of_card_symmDiff (card_clusterSet_eq T U a)
    (Biology.Phylogenetics.PathRearrangement.rfDist_of_isNNIStep h a)
  refine ⟨C, hC, C', hC', hU, fun hl => hC' ?_⟩
  have hC'U : C' ∈ clusterSet U a := hU ▸ Finset.mem_insert_self _ _
  refine mem_of_laminar T a ((isBinaryHierarchy_clusterSet U a).2.1 C' hC'U).1
    ((isBinaryHierarchy_clusterSet U a).2.1 C' hC'U).2 fun D hD => ?_
  by_cases hDC : D = C
  · exact hDC ▸ hl
  · exact laminar_of_mem U a hC'U (hU ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hD⟩))

/-! ### Following the positions of clusters along a path -/

section Slots

variable {k : ℕ} (cs : ℕ → Finset (Finset X)) (C C' : ℕ → Finset X)

/- The cluster at time `j` in the position of the cluster `c` of time `0`. -/
private def rep : ℕ → Finset X → Finset X
  | 0, c => c
  | j + 1, c => if rep j c = C j then C' j else rep j c

variable {cs C C'}
variable (hex : ∀ j < k, C j ∈ cs j ∧ C' j ∉ cs j ∧ cs (j + 1) = insert (C' j) ((cs j).erase (C j)))
include hex

omit [Fintype X] in
private theorem rep_mem {c : Finset X} (hc : c ∈ cs 0) : ∀ j ≤ k, rep C C' j c ∈ cs j
  | 0, _ => hc
  | j + 1, hj => by
    obtain ⟨-, -, he⟩ := hex j (by omega)
    have ih := rep_mem hc j (by omega)
    rw [he, rep]
    split_ifs with h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, ih⟩)

omit [Fintype X] in
private theorem rep_injOn : ∀ j ≤ k, Set.InjOn (rep C C' j) (cs 0)
  | 0, _ => fun _ _ _ _ h => h
  | j + 1, hj => by
    intro c hc d hd h
    obtain ⟨-, hC', -⟩ := hex j (by omega)
    have ih := rep_injOn j (by omega)
    have mc := rep_mem hex hc j (by omega)
    have md := rep_mem hex hd j (by omega)
    simp only [rep] at h
    split_ifs at h with h1 h2 h2
    · exact ih hc hd (h1.trans h2.symm)
    · exact absurd (h ▸ md) hC'
    · exact absurd (h.symm ▸ mc) hC'
    · exact ih hc hd h

omit [Fintype X] in
private theorem card_cs (hcard : ∀ j ≤ k, (cs j).card = (cs 0).card) {j : ℕ} (hj : j ≤ k) :
    (cs 0).image (rep C C' j) = cs j := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact rep_mem hex hc j hj
  · rw [Finset.card_image_of_injOn (rep_injOn hex j hj), hcard j hj]

omit [Fintype X] in
/- At each step exactly one position changes. -/
private theorem existsUnique_rep (hcard : ∀ j ≤ k, (cs j).card = (cs 0).card) {j : ℕ} (hj : j < k) :
    ((cs 0).filter fun c => rep C C' j c = C j).card = 1 := by
  obtain ⟨hC, -, -⟩ := hex j hj
  rw [← card_cs hex hcard hj.le] at hC
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hC
  rw [Finset.card_eq_one]
  refine ⟨c, Finset.ext fun d => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hde⟩
    exact rep_injOn hex j hj.le hd hc (hde.trans hce.symm)
  · rintro rfl
    exact ⟨hc, hce⟩

omit hex [Fintype X] in
/- The number of times the position of `c` changes. -/
private def changes (k : ℕ) (C C' : ℕ → Finset X) (c : Finset X) : ℕ :=
  ((Finset.range k).filter fun j => rep C C' j c = C j).card

omit [Fintype X] in
private theorem sum_changes (hcard : ∀ j ≤ k, (cs j).card = (cs 0).card) :
    ∑ c ∈ cs 0, changes k C C' c = k := by
  simp only [changes, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range k, ∑ c ∈ cs 0, (if rep C C' j c = C j then 1 else 0)
      = ∑ j ∈ Finset.range k, 1 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.card_filter]
        exact existsUnique_rep hex hcard (Finset.mem_range.mp hj)
    _ = k := by simp

omit hex [Fintype X] in
private theorem rep_eq_of_changes_zero {c : Finset X} (h0 : changes k C C' c = 0) :
    ∀ j ≤ k, rep C C' j c = c
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := rep_eq_of_changes_zero h0 j (by omega)
    have hn : rep C C' j c ≠ C j := by
      intro h
      have : j ∈ (Finset.range k).filter fun j => rep C C' j c = C j :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      rw [changes, Finset.card_eq_zero] at h0
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _)
    rw [ih] at hn
    simp only [rep, ih, hn, ↓reduceIte]

omit hex [Fintype X] in
/- A position that changes exactly once, at time `t`. -/
private theorem rep_of_changes_one {c : Finset X} (h1 : changes k C C' c = 1) :
    ∃ t < k, rep C C' t c = C t ∧ (∀ j ≤ t, rep C C' j c = c) ∧
      ∀ j, t < j → j ≤ k → rep C C' j c = C' t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
  have htm : t ∈ (Finset.range k).filter fun j => rep C C' j c = C j := by
    rw [ht]; exact Finset.mem_singleton_self t
  obtain ⟨htk, hrt⟩ := Finset.mem_filter.mp htm
  have only : ∀ j < k, rep C C' j c = C j → j = t := fun j hj h =>
    Finset.mem_singleton.mp (ht ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩)
  have htk' := Finset.mem_range.mp htk
  refine ⟨t, htk', hrt, ?_, ?_⟩
  · intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih' := ih (by omega)
      have hn : rep C C' j c ≠ C j := fun h => by have := only j (by omega) h; omega
      rw [ih'] at hn
      simp only [rep, ih', hn, ↓reduceIte]
  · intro j hj hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge t j with htj | htj
      · have ih' := ih htj (by omega)
        have hn : rep C C' j c ≠ C j := fun h => by have := only j (by omega) h; omega
        rw [ih'] at hn
        simp only [rep, ih', hn, ↓reduceIte]
      · obtain rfl : j = t := by omega
        simp only [rep, hrt, ↓reduceIte]

end Slots

/-! ### The lower bound -/

/- **Lower bound for the nni distance.** Follow the position of each cluster along a path of
at most `K` nni steps from `T₁` to `T₂`. The clusters of `T₁` missing from `T₂` whose position
changes exactly once, at time `t p`, to the cluster `μ p` of `T₂`, form a set `Pm` with:
`μ p` is a cluster of `T₂` missing from `T₁`, neither nested in nor disjoint from `p`; `μ` and
`t` are injective; and `μ p` is nested in or disjoint from every `p'` changed later. The other
positions change at least twice, so `2 |P| ≤ K + |Pm|` for the set `P` of clusters of `T₁`
missing from `T₂`. -/
theorem triangular_of_nniDistanceAtMost {T₁ T₂ : UnrootedBinaryTree X} {K : ℕ}
    (h : NNIDistance.NNIDistanceAtMost T₁ T₂ K) (a : X) :
    ∃ (Pm : Finset (Finset X)) (μ : Finset X → Finset X) (t : Finset X → ℕ),
      Pm ⊆ clusterSet T₁ a \ clusterSet T₂ a ∧
      (∀ p ∈ Pm, μ p ∈ clusterSet T₂ a \ clusterSet T₁ a ∧ ¬ Laminar2 (μ p) p) ∧
      Set.InjOn μ Pm ∧ Set.InjOn t Pm ∧
      (∀ p ∈ Pm, ∀ p' ∈ Pm, t p < t p' → Laminar2 (μ p) p') ∧
      2 * (clusterSet T₁ a \ clusterSet T₂ a).card ≤ K + Pm.card := by
  classical
  obtain ⟨k, S, hk, h0, hstep, hlast⟩ := h
  let cs : ℕ → Finset (Finset X) := fun j => if hj : j ≤ k then clusterSet (S ⟨j, by omega⟩) a
    else ∅
  have cs_of : ∀ j (hj : j ≤ k), cs j = clusterSet (S ⟨j, by omega⟩) a := fun j hj => by
    simp only [cs, hj, ↓reduceDIte]
  have hex' : ∀ j, ∃ D D' : Finset X, j < k → D ∈ cs j ∧ D' ∉ cs j ∧
      cs (j + 1) = insert D' ((cs j).erase D) ∧ ¬ Laminar2 D' D := by
    intro j
    by_cases hj : j < k
    · obtain ⟨D, hD, D', hD', he, hl⟩ := exists_exchange_of_isNNIStep (hstep ⟨j, hj⟩) a
      have e2 : (⟨j, hj⟩ : Fin k).succ = ⟨j + 1, by omega⟩ := rfl
      rw [e2] at he
      refine ⟨D, D', fun _ => ?_⟩
      rw [cs_of j hj.le, cs_of (j + 1) hj]
      exact ⟨hD, hD', he, hl⟩
    · exact ⟨∅, ∅, fun h => absurd h hj⟩
  choose C C' hCC using hex'
  have hex : ∀ j < k, C j ∈ cs j ∧ C' j ∉ cs j ∧ cs (j + 1) = insert (C' j) ((cs j).erase (C j)) :=
    fun j hj => ⟨(hCC j hj).1, (hCC j hj).2.1, (hCC j hj).2.2.1⟩
  have hinc : ∀ j < k, ¬ Laminar2 (C' j) (C j) := fun j hj => (hCC j hj).2.2.2
  have hcs0 : cs 0 = clusterSet T₁ a := by
    rw [cs_of 0 (Nat.zero_le k)]
    exact (clusterSet_eq_of_iso h0 a).symm
  have hcsk : cs k = clusterSet T₂ a := by
    rw [cs_of k le_rfl]
    exact clusterSet_eq_of_iso hlast a
  have hcard : ∀ j ≤ k, (cs j).card = (cs 0).card := by
    intro j hj
    rw [cs_of j hj, cs_of 0 (Nat.zero_le k)]
    exact card_clusterSet_eq _ _ a
  have lam : ∀ j ≤ k, ∀ D ∈ cs j, ∀ E ∈ cs j, Laminar2 D E := by
    intro j hj D hD E hE
    rw [cs_of j hj] at hD hE
    exact laminar_of_mem _ a hD hE
  set P := cs 0 \ cs k with hP
  have hpos : ∀ p ∈ P, 1 ≤ changes k C C' p := by
    intro p hp
    obtain ⟨hp0, hpk⟩ := Finset.mem_sdiff.mp hp
    by_contra h0'
    have := rep_eq_of_changes_zero (Nat.eq_zero_of_not_pos h0') k le_rfl
    exact hpk (this ▸ rep_mem hex hp0 k le_rfl)
  have hone : ∀ p ∈ P.filter (fun p => changes k C C' p = 1), ∃ t < k, rep C C' t p = C t ∧
      (∀ j ≤ t, rep C C' j p = p) ∧ ∀ j, t < j → j ≤ k → rep C C' j p = C' t :=
    fun p hp => rep_of_changes_one (Finset.mem_filter.mp hp).2
  have hone' : ∀ p, ∃ t, p ∈ P.filter (fun p => changes k C C' p = 1) → t < k ∧
      rep C C' t p = C t ∧ (∀ j ≤ t, rep C C' j p = p) ∧
      ∀ j, t < j → j ≤ k → rep C C' j p = C' t := by
    intro p
    by_cases hp : p ∈ P.filter (fun p => changes k C C' p = 1)
    · obtain ⟨t, ht, h1, h2, h3⟩ := hone p hp
      exact ⟨t, fun _ => ⟨ht, h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose t ht using hone'
  set Pm := P.filter (fun p => changes k C C' p = 1) with hPm
  have tC : ∀ p ∈ Pm, C (t p) = p := fun p hp => by
    rw [← (ht p hp).2.1]; exact (ht p hp).2.2.1 (t p) le_rfl
  have repk : ∀ p ∈ Pm, rep C C' k p = C' (t p) := fun p hp =>
    (ht p hp).2.2.2 k (ht p hp).1 le_rfl
  have hP0 : ∀ p ∈ Pm, p ∈ cs 0 := fun p hp =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  refine ⟨Pm, fun p => C' (t p), t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hcs0, ← hcsk]
    exact (Finset.mem_filter.mp hp).1
  · intro p hp
    have hl := hinc (t p) (ht p hp).1
    rw [tC p hp] at hl
    refine ⟨Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩, hl⟩
    · change C' (t p) ∈ clusterSet T₂ a
      rw [← hcsk, ← repk p hp]
      exact rep_mem hex (hP0 p hp) k le_rfl
    · rw [← hcs0] at hm
      exact hl (lam 0 (Nat.zero_le k) _ hm p (hP0 p hp))
  · intro p hp p' hp' he
    have e := (repk p hp).trans (he.trans (repk p' hp').symm)
    exact rep_injOn hex k le_rfl (hP0 p hp) (hP0 p' hp') e
  · intro p hp p' hp' he
    rw [← tC p hp, ← tC p' hp']
    exact congrArg C he
  · intro p hp p' hp' hlt
    have hp1 : t p + 1 ≤ k := (ht p hp).1
    have m1 : C' (t p) ∈ cs (t p + 1) := by
      rw [(hex (t p) (ht p hp).1).2.2]
      exact Finset.mem_insert_self _ _
    have m2 : p' ∈ cs (t p + 1) := by
      rw [← (ht p' hp').2.2.1 (t p + 1) (by omega)]
      exact rep_mem hex (hP0 p' hp') _ hp1
    exact lam _ hp1 _ m1 _ m2
  · have hsum := sum_changes hex hcard
    have hsub : P ⊆ cs 0 := Finset.sdiff_subset
    have h1 : ∑ c ∈ P, changes k C C' c ≤ ∑ c ∈ cs 0, changes k C C' c :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ c ∈ P, (if changes k C C' c = 1 then 1 else 2) ≤ ∑ c ∈ P, changes k C C' c := by
      refine Finset.sum_le_sum fun c hc => ?_
      have := hpos c hc
      split_ifs with h
      · omega
      · omega
    have h3 : ∑ c ∈ P, (if changes k C C' c = 1 then 1 else 2) =
        Pm.card + 2 * (P.card - Pm.card) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      have := Finset.card_filter_add_card_filter_not (s := P)
        (fun c => changes k C C' c = 1)
      rw [hPm]
      omega
    have h4 : Pm.card ≤ P.card := Finset.card_filter_le _ _
    have h5 : (clusterSet T₁ a \ clusterSet T₂ a).card = P.card := by rw [hP, hcs0, hcsk]
    omega

open SimpleGraph

/-! ### Local versions of private results in `CSLibExt.Complexity.NPComplete.NNIDistanceMemNP` -/

section FromMemNP

variable {V W X : Type}

/- `G` is a tree in which the vertices `ℓ x` have degree one and all others degree three. -/
private structure Binary (ℓ : X → V) (G : SimpleGraph V) : Prop where
  tree : G.IsTree
  one : ∀ x, (G.neighborSet (ℓ x)).ncard = 1
  three : ∀ v, v ∉ Set.range ℓ → (G.neighborSet v).ncard = 3

/- `b` is a neighbor of `u` other than `v`, and `c` a neighbor of `v` other than `u`, for an edge
`uv` of `G`: the condition for the nni operation `nniSwap G u v b c`. -/
private structure Move (G : SimpleGraph V) (u v b c : V) : Prop where
  uv : G.Adj u v
  ub : G.Adj u b
  vc : G.Adj v c
  bv : b ≠ v
  cu : c ≠ u

private theorem swap_adj {G : SimpleGraph V} {u v b c x y : V} :
    (nniSwap G u v b c).Adj x y ↔ (G.Adj x y ∧ s(x, y) ≠ s(u, b) ∧ s(x, y) ≠ s(v, c)) ∨
      ((s(x, y) = s(u, c) ∨ s(x, y) = s(v, b)) ∧ x ≠ y) := by
  simp only [nniSwap, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, ne_eq]

private theorem swap_adj_of_ne {G : SimpleGraph V} {u v b c x : V} (hu : x ≠ u) (hv : x ≠ v)
    (hb : x ≠ b) (hc : x ≠ c) (y : V) : (nniSwap G u v b c).Adj x y ↔ G.Adj x y := by
  rw [swap_adj]
  grind

private theorem edge_ne {x y a b : V} (hx : x ≠ a) (hy : y ≠ a) : s(x, y) ≠ s(a, b) := fun e =>
  (Sym2.eq_iff.1 e).elim (fun h => hx h.1) fun h => hy h.2

private theorem no_triangle {G : SimpleGraph V} (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) : ¬ G.Adj a c := fun hac => by
  classical
  exact hG.cliqueFree_three {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

private theorem ncard_swap {G : SimpleGraph V} {u v b c : V} (hG : G.IsAcyclic)
    (h : Move G u v b c) (w : V) :
    ((nniSwap G u v b c).neighborSet w).ncard = (G.neighborSet w).ncard := by
  have huc : ¬ G.Adj u c := no_triangle hG h.uv h.vc
  have hvb : ¬ G.Adj v b := no_triangle hG h.uv.symm h.ub
  have hbc : b ≠ c := fun e => hvb (e ▸ h.vc)
  have h1 := h.uv.ne
  have h2 := h.ub.ne
  have h3 := h.vc.ne
  have h4 := h.bv
  have h5 := h.cu
  have key : ∀ (a d : V), a ∉ G.neighborSet w → d ∈ G.neighborSet w →
      (nniSwap G u v b c).neighborSet w = insert a (G.neighborSet w \ {d}) →
      ((nniSwap G u v b c).neighborSet w).ncard = (G.neighborSet w).ncard :=
    fun a d ha hd e => by rw [e, Set.ncard_exchange ha hd]
  by_cases hwu : w = u
  · subst hwu
    refine key c b huc h.ub (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwv : w = v
  · subst hwv
    refine key b c hvb h.vc (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwb : w = b
  · subst hwb
    refine key v u (fun e => hvb e.symm) h.ub.symm (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwc : w = c
  · subst hwc
    refine key u v (fun e => huc e.symm) h.vc.symm (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  congr 1
  ext y
  simp only [mem_neighborSet, swap_adj]
  grind

private theorem Move.binary [Finite V] {ℓ : X → V} {G : SimpleGraph V} {u v b c : V}
    (h : Move G u v b c) (hG : Binary ℓ G) : Binary ℓ (nniSwap G u v b c) := by
  refine ⟨?_, fun x => by rw [ncard_swap hG.tree.isAcyclic h, hG.one],
    fun w hw => by rw [ncard_swap hG.tree.isAcyclic h, hG.three w hw]⟩
  have h1 := h.uv.ne
  have h4 := h.bv
  have h5 := h.cu
  have huv : (nniSwap G u v b c).Adj u v := swap_adj.2 (by have := h.uv; grind)
  have huc : (nniSwap G u v b c).Adj u c := swap_adj.2 (by grind)
  have hvb : (nniSwap G u v b c).Adj v b := swap_adj.2 (by grind)
  have hreach : ∀ x y, G.Adj x y → (nniSwap G u v b c).Reachable x y := by
    intro x y hxy
    by_cases e₁ : s(x, y) = s(u, b)
    · rcases Sym2.eq_iff.1 e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.reachable.trans hvb.reachable
      · exact (huv.reachable.trans hvb.reachable).symm
    by_cases e₂ : s(x, y) = s(v, c)
    · rcases Sym2.eq_iff.1 e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.symm.reachable.trans huc.reachable
      · exact (huv.symm.reachable.trans huc.reachable).symm
    exact (swap_adj.2 (Or.inl ⟨hxy, e₁, e₂⟩)).reachable
  have hconn : (nniSwap G u v b c).Connected := by
    have := hG.tree.connected.nonempty
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hG.tree.connected.preconnected x y
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hreach _ _ hxy).trans ih
  have hE := hG.tree.ncard_edgeSet_add_one
  have hsub : (nniSwap G u v b c).edgeSet ⊆
      (G.edgeSet \ {s(u, b), s(v, c)}) ∪ {s(u, c), s(v, b)} := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, swap_adj, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
  have hle : (nniSwap G u v b c).edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h₁ := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h₂ := Set.ncard_union_le (G.edgeSet \ {s(u, b), s(v, c)}) {s(u, c), s(v, b)}
    have h₃ := Set.ncard_insert_le s(u, c) {s(v, b)}
    rw [Set.ncard_singleton] at h₃
    have h₄ : ({s(u, b), s(v, c)} : Set (Sym2 V)).ncard = 2 := Set.ncard_pair (by grind)
    have h₅ : ({s(u, b), s(v, c)} : Set (Sym2 V)) ⊆ G.edgeSet := by
      rintro e (rfl | rfl)
      exacts [h.ub, h.vc]
    have h₆ := Set.ncard_sdiff_add_ncard_of_subset h₅ (Set.toFinite _)
    omega
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at hge
  exact isTree_iff_connected_and_card.2 ⟨hconn, by rw [Nat.card_coe_set_eq]; omega⟩

/- The leaf of the taxon `x`, as a vertex. -/
private def leafAt (T : UnrootedBinaryTree X) (x : X) : T.V := T.label x

private theorem leafAt_injective (T : UnrootedBinaryTree X) : Function.Injective (leafAt T) :=
  fun _ _ h => T.label.injective (Subtype.ext h)

private theorem mem_range_leafAt {T : UnrootedBinaryTree X} {v : T.V} :
    v ∈ Set.range (leafAt T) ↔ T.G.degree v = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (T.label x).2
  · intro h
    exact ⟨T.label.symm ⟨v, h⟩, congrArg Subtype.val (T.label.apply_symm_apply ⟨v, h⟩)⟩

private theorem binary_leafAt (T : UnrootedBinaryTree X) : Binary (leafAt T) T.G where
  tree := T.isTree
  one x := by rw [ncard_neighborSet]; exact (T.label x).2
  three v hv := by
    rw [ncard_neighborSet]
    exact T.degree_eq_three v fun h => hv (mem_range_leafAt.2 h)

/- The unrooted binary tree of a graph with the same vertices and leaves as `T`. -/
private noncomputable def treeOf (T : UnrootedBinaryTree X) {G : SimpleGraph T.V}
    (hG : Binary (leafAt T) G) : UnrootedBinaryTree X := by
  classical
  exact
  { V := T.V
    G := G
    isTree := hG.tree
    label := Equiv.ofBijective (fun x => ⟨leafAt T x, by rw [← ncard_neighborSet, hG.one x]⟩)
      ⟨fun x y h => leafAt_injective T (by simpa only [Subtype.mk.injEq] using h), fun v => by
        by_contra hv
        have h := hG.three v.1 fun ⟨x, hx⟩ => hv ⟨x, Subtype.ext hx⟩
        rw [ncard_neighborSet, v.2] at h
        omega⟩
    degree_eq_three := fun v hv => by
      rw [← ncard_neighborSet]
      exact hG.three v fun ⟨x, hx⟩ => hv (by rw [← ncard_neighborSet, ← hx, hG.one x]) }

end FromMemNP

/-! ### Private lemmas from `Domains.Biology.Phylogenetics.RFDistancesRearrangements` -/

section FromRF

variable {X : Type} [Fintype X] [DecidableEq X]
variable {V : Type} {G : SimpleGraph V}

-- Deleting an edge does not disconnect a vertex from its nearer endpoint: a shortest walk
-- to that endpoint cannot visit the other one.
private theorem avoid_edge {o i x : V} (hc : G.Connected) (hne : o ≠ i)
    (h : G.dist x i ≤ G.dist x o) : (G.deleteEdges {s(o, i)}).Reachable x i := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x i
  apply reachable_deleteEdges_iff_exists_walk.mpr
  refine ⟨w, fun he => ?_⟩
  have hm := w.fst_mem_support_of_mem_edges he
  have := w.length_takeUntil_lt_length hm hne
  have := SimpleGraph.dist_le (w.takeUntil o hm)
  omega

private def shore (G : SimpleGraph V) (o i : V) : Set V := {x | G.dist x i < G.dist x o}

private theorem shore_reach {o i x : V} (ht : G.IsTree) (h : G.Adj o i) :
    x ∈ shore G o i ↔ (G.deleteEdges {s(o, i)}).Reachable x i := by
  constructor
  · exact fun hx => avoid_edge ht.connected h.ne (le_of_lt hx)
  · intro ri
    by_contra hn
    have ro := avoid_edge ht.connected h.ne.symm (le_of_not_gt hn)
    rw [show s(i, o) = s(o, i) from Sym2.eq_swap] at ro
    exact (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h) (ro.symm.trans ri)

-- The indicated oriented edge is the sole crossing from outside the set to inside it.
private structure Crossing (G : SimpleGraph V) (P : Set V) (o i : V) : Prop where
  adj : G.Adj o i
  outside : o ∉ P
  inside : i ∈ P
  only : ∀ x y, G.Adj x y → x ∉ P → y ∈ P → x = o ∧ y = i

private theorem shore_crossing {o i : V} (ht : G.IsTree) (h : G.Adj o i) :
    Crossing G (shore G o i) o i := by
  have ho : o ∉ shore G o i := by simp [shore]
  have hi : i ∈ shore G o i := by simp [shore, dist_eq_one_iff_adj.mpr h.symm]
  refine ⟨h, ho, hi, fun x y hxy hx hy => ?_⟩
  by_cases he : s(x, y) = s(o, i)
  · rcases Sym2.eq_iff.mp he with e | ⟨rfl, rfl⟩
    · exact e
    · exact (hx hi).elim
  · have ha : (G.deleteEdges {s(o, i)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
    exact (hx ((shore_reach ht h).mpr (ha.reachable.trans ((shore_reach ht h).mp hy)))).elim

private theorem along {P : Set V} (hh : ∀ x y, G.Adj x y → (x ∈ P ↔ y ∈ P))
    {x y : V} (r : G.Reachable x y) : x ∈ P ↔ y ∈ P := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hh _ _ h).trans ih

private theorem Crossing.eq_shore {P : Set V} {o i : V} (h : Crossing G P o i) (ht : G.IsTree) :
    P = shore G o i := by
  have const : ∀ x y, (G.deleteEdges {s(o, i)}).Adj x y → (x ∈ P ↔ y ∈ P) := by
    intro x y hxy
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp hxy
    have hne : s(x, y) ≠ s(o, i) := hn
    have k₁ := h.only x y ha
    have k₂ := h.only y x ha.symm
    grind [Sym2.eq_iff]
  ext x
  rw [shore_reach ht h.adj]
  constructor
  · intro hx
    by_contra hn
    have hs := mt (shore_reach ht h.adj).mp hn
    have ro := avoid_edge ht.connected h.adj.ne.symm (le_of_not_gt hs)
    rw [show s(i, o) = s(o, i) from Sym2.eq_swap] at ro
    exact h.outside ((along const ro).mp hx)
  · exact fun r => (along const r).mpr h.inside

private theorem toward_unique {x u : V} (ht : G.IsTree) (hne : u ≠ x) :
    ∃! z, G.Adj u z ∧ x ∈ shore G u z := by
  classical
  obtain ⟨z, hz, hd⟩ := SimpleGraph.exists_parent ht.connected hne
  have hz' : x ∈ shore G u z := by change G.dist x z < G.dist x u; omega
  obtain ⟨w, hw, -⟩ := ht.connected.exists_path_of_dist x u
  have key : ∀ y, G.Adj u y → x ∈ shore G u y → y = w.penultimate := by
    intro y ha hy
    apply hw.eq_penultimate_of_mem_edges
    apply w.mem_edges_of_not_reachable_deleteEdges
    intro r
    exact (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic ha)
      (r.symm.trans ((shore_reach ht ha).mp hy))
  exact ⟨z, ⟨hz, hz'⟩, fun y hy => (key y hy.1 hy.2).trans (key z hz hz').symm⟩

private theorem side_mem {T : UnrootedBinaryTree X} {u v : T.V} (h : T.G.Adj u v) :
    edgeSide T u v ∈ edgeSplits T :=
  Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨by simp, h⟩, rfl⟩

omit [DecidableEq X] in
private theorem mem_side {T : UnrootedBinaryTree X} {x : X} {u v : T.V} :
    x ∈ edgeSide T u v ↔ (T.label x : T.V) ∈ shore T.G u v := by simp [edgeSide, shore]

private theorem cluster_of_side {T : UnrootedBinaryTree X} {C : Finset X} {a : X}
    (hs : C ∈ edgeSplits T) (ha : a ∉ C) : C ∈ clusterSet T a := by
  rw [clusterSet_eq_filter]
  exact Finset.mem_filter.mpr ⟨hs, ha⟩

omit [DecidableEq X] in
private theorem side_nonempty (a : X) {T : UnrootedBinaryTree X} {u v : T.V} (h : T.G.Adj u v) :
    (edgeSide T u v).Nonempty := by
  classical
  by_cases hm : a ∈ edgeSide T u v
  · exact ⟨a, hm⟩
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 _ (cluster_of_side (side_mem h) hm)).1

-- On each oriented dart only the endpoint at the cut is relocated; the other end is fixed.
open Classical in
private noncomputable def relocate (u v b c x y : V) : V :=
  if x = u ∧ y = b then v else if x = v ∧ y = c then u else x

private theorem swapped_darts {u v b c x y : V} (hub : G.Adj u b)
    (hbv : b ≠ v) (hvc : G.Adj v c) (hcu : c ≠ u) :
    (nniSwap G u v b c).Adj x y ↔ ∃ t z, G.Adj t z ∧
      x = relocate u v b c t z ∧ y = relocate u v b c z t := by
  classical
  have hbu := hub.ne.symm
  have hcv := hvc.ne.symm
  simp only [nniSwap, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨ha, hn⟩ | ⟨hs, -⟩)
    · exact ⟨x, y, ha, by unfold relocate; split_ifs <;> grind,
        by unfold relocate; split_ifs <;> grind⟩
    · rcases hs with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> subst x <;> subst y
      · exact ⟨v, c, hvc, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨c, v, hvc.symm, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨u, b, hub, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨b, u, hub.symm, by simp_all [relocate], by simp_all [relocate]⟩
  · rintro ⟨t, z, ha, rfl, rfl⟩
    unfold relocate
    split_ifs <;> grind

private theorem Crossing.transfer {P : Set V} {o i u v b c : V} (h : Crossing G P o i)
    (huv : G.Adj u v) (hub : G.Adj u b) (hbv : b ≠ v) (hvc : G.Adj v c) (hcu : c ≠ u)
    (he : s(u, v) ≠ s(o, i)) : Crossing (nniSwap G u v b c) P
      (relocate u v b c o i) (relocate u v b c i o) := by
  have same : u ∈ P ↔ v ∈ P := by
    have h₁ := h.only u v huv
    have h₂ := h.only v u huv.symm
    grind [Sym2.eq_iff]
  have keep (x y : V) : relocate u v b c x y ∈ P ↔ x ∈ P := by
    unfold relocate
    split_ifs <;> grind
  refine ⟨(swapped_darts hub hbv hvc hcu).mpr ⟨o, i, h.adj, rfl, rfl⟩,
    fun ho => h.outside ((keep o i).mp ho), (keep i o).mpr h.inside, ?_⟩
  intro x y hxy hx hy
  obtain ⟨t, z, ha, rfl, rfl⟩ := (swapped_darts hub hbv hvc hcu).mp hxy
  obtain ⟨rfl, rfl⟩ := h.only t z ha (fun ht => hx ((keep t z).mpr ht)) ((keep z t).mp hy)
  exact ⟨rfl, rfl⟩

omit [DecidableEq X] in
private theorem moved_side {T U : UnrootedBinaryTree X} {u v b c o i : T.V} (huv : T.G.Adj u v)
    (hub : T.G.Adj u b) (hbv : b ≠ v) (hvc : T.G.Adj v c) (hcu : c ≠ u)
    (φ : nniSwap T.G u v b c ≃g U.G) (hlab : ∀ x, φ (T.label x) = U.label x)
    (h : T.G.Adj o i) (he : s(u, v) ≠ s(o, i)) :
    U.G.Adj (φ (relocate u v b c o i)) (φ (relocate u v b c i o)) ∧
    edgeSide T o i = edgeSide U (φ (relocate u v b c o i)) (φ (relocate u v b c i o)) := by
  have hc := (shore_crossing T.isTree h).transfer huv hub hbv hvc hcu he
  refine ⟨φ.map_rel_iff.mpr hc.adj, ?_⟩
  ext x
  rw [mem_side, mem_side, hc.eq_shore (φ.isTree_iff.mpr U.isTree)]
  simp only [shore, Set.mem_ofPred_eq, ← hlab, φ.dist_eq]

omit [Fintype X] [DecidableEq X] in
private theorem third_arm {T : UnrootedBinaryTree X} {u v b : T.V} (hu : T.G.degree u ≠ 1)
    (hv : T.G.Adj u v) (hb : T.G.Adj u b) (hne : b ≠ v) : ∃ d, d ≠ v ∧ d ≠ b ∧ T.G.Adj u d ∧
      ∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d := by
  classical
  let S := (T.G.neighborFinset u).erase v
  have hvm := (T.G.mem_neighborFinset u v).mpr hv
  have hbm : b ∈ S := Finset.mem_erase.mpr ⟨hne, (T.G.mem_neighborFinset u b).mpr hb⟩
  have hcard : (S.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hbm]
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvm, card_neighborFinset_eq_degree, T.degree_eq_three u hu]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hd' : d ∈ S.erase b := hd ▸ Finset.mem_singleton_self d
  obtain ⟨hdb, hdS⟩ := Finset.mem_erase.mp hd'
  obtain ⟨hdv, hdn⟩ := Finset.mem_erase.mp hdS
  refine ⟨d, hdv, hdb, (T.G.mem_neighborFinset u d).mp hdn, fun z hz => ?_⟩
  by_cases a : z = v
  · exact Or.inl a
  by_cases b' : z = b
  · exact Or.inr (Or.inl b')
  have hm : z ∈ S.erase b := Finset.mem_erase.mpr ⟨b',
    Finset.mem_erase.mpr ⟨a, (T.G.mem_neighborFinset u z).mpr hz⟩⟩
  exact Or.inr (Or.inr (Finset.mem_singleton.mp (hd ▸ hm)))

omit [DecidableEq X] in
private theorem arms_disjoint {T : UnrootedBinaryTree X} {u v b : T.V} (hv : T.G.Adj u v)
    (hb : T.G.Adj u b) (hne : v ≠ b) : Disjoint (edgeSide T u v) (edgeSide T u b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hux : u ≠ (T.label x : T.V) := by
    intro he
    have hs := mem_side.mp hx
    simp [shore, ← he] at hs
  obtain ⟨z, -, hz⟩ := toward_unique T.isTree hux
  exact hne ((hz v ⟨hv, mem_side.mp hx⟩).trans (hz b ⟨hb, mem_side.mp hy⟩).symm)

private theorem central_union {T : UnrootedBinaryTree X} {u v b d : T.V} (hu : T.G.degree u ≠ 1)
    (hv : T.G.Adj u v) (hb : T.G.Adj u b) (hd : T.G.Adj u d) (hbv : b ≠ v) (hdv : d ≠ v)
    (cover : ∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d) :
    edgeSide T u b ∪ edgeSide T u d = edgeSide T v u := by
  rw [← compl_edgeSide T hv]
  ext x
  rw [Finset.mem_union, Finset.mem_compl]
  constructor
  · rintro (h | h)
    · exact Finset.disjoint_left.mp (arms_disjoint hb hv hbv) h
    · exact Finset.disjoint_left.mp (arms_disjoint hd hv hdv) h
  · intro h
    have hx : u ≠ (T.label x : T.V) := fun e => hu (e ▸ (T.label x).2)
    obtain ⟨z, ⟨hz, hm⟩, -⟩ := toward_unique T.isTree hx
    rcases cover z hz with rfl | rfl | rfl
    · exact (h (mem_side.mpr hm)).elim
    · exact Or.inl (mem_side.mpr hm)
    · exact Or.inr (mem_side.mpr hm)

end FromRF

/-! ### Exchanges of clusters are nni steps -/

section Exchange

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/- In a family of pairwise nested-or-disjoint sets, let `C = A ⊔ B` and `C ⊔ D` be members and let
`C'` replace `C` in a binary hierarchy. If `C'` is neither nested in nor disjoint from `C`, then
`C' = A ∪ D` or `C' = B ∪ D`. -/
private theorem exchange_shape {S : Finset X} {H : Finset (Finset X)} {C C' A B D : Finset X}
    (hH' : IsBinaryHierarchy S (insert C' (H.erase C)))
    (hlam : ∀ Y ∈ H, ∀ Z ∈ H, Y ⊆ Z ∨ Z ⊆ Y ∨ Disjoint Y Z)
    (hinc : ¬ (C' ⊆ C ∨ C ⊆ C' ∨ Disjoint C' C))
    (hC : C ∈ H) (hA : A ∈ H) (hB : B ∈ H) (hD : D ∈ H) (hP : C ∪ D ∈ H)
    (hAB : Disjoint A B) (hABC : A ∪ B = C) (hCD : Disjoint C D)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hDn : D.Nonempty) :
    C' = A ∪ D ∨ C' = B ∪ D := by
  have hCn : C.Nonempty := hABC ▸ hAn.mono Finset.subset_union_left
  have hCD' : C ≠ C ∪ D := fun h => by
    obtain ⟨d, hd⟩ := hDn
    exact Finset.disjoint_left.mp hCD (h ▸ Finset.mem_union_right C hd) hd
  -- every member strictly containing `C` contains `C ∪ D`
  have parent : ∀ Y ∈ H, C ⊂ Y → C ∪ D ⊆ Y := by
    intro Y hY hCY
    rcases hlam Y hY D hD with h | h | h
    · obtain ⟨c, hc⟩ := hCn
      exact absurd (h (hCY.1 hc)) (Finset.disjoint_left.mp hCD hc)
    · exact Finset.union_subset hCY.1 h
    · exfalso
      obtain ⟨y, hyY, hyC⟩ := Finset.exists_of_ssubset hCY
      have hyD : y ∉ D := Finset.disjoint_left.mp h hyY
      rcases hlam Y hY (C ∪ D) hP with h' | h' | h'
      · exact (Finset.mem_union.mp (h' hyY)).elim hyC hyD
      · obtain ⟨d, hd⟩ := hDn
        exact Finset.disjoint_left.mp h (h' (Finset.mem_union_right C hd)) hd
      · obtain ⟨c, hc⟩ := hCn
        exact Finset.disjoint_left.mp h' (hCY.1 hc) (Finset.mem_union_left D hc)
  -- `C ∪ D` splits in the new hierarchy
  have hPn : (C ∪ D).Nonempty := hCn.mono Finset.subset_union_left
  have hP' : C ∪ D ∈ insert C' (H.erase C) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCD'.symm, hP⟩)
  have hcard : 1 < (C ∪ D).card := by
    rw [Finset.card_union_of_disjoint hCD]
    have := hCn.card_pos; have := hDn.card_pos; omega
  obtain ⟨X1, hX1, X2, hX2, hX12, hXu⟩ := hH'.2.2.2.2 _ hP' hcard
  have hX1n := (hH'.2.1 X1 hX1).1
  have hX2n := (hH'.2.1 X2 hX2).1
  -- a member of `H` other than `C` cannot be one of the two parts together with another such
  have key : ∀ Y ∈ H, ∀ Z ∈ H, Y ≠ C → Z ≠ C → Disjoint Y Z → Y ∪ Z = C ∪ D → False := by
    intro Y hY Z hZ hYC hZC hYZ hu
    have hYs : Y ⊆ C ∪ D := hu ▸ Finset.subset_union_left
    have hZs : Z ⊆ C ∪ D := hu ▸ Finset.subset_union_right
    rcases hlam Y hY C hC with h | h | h
    · -- `Y ⊊ C`: then `Z` meets `C` and `D`
      have hYC' : Y ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨h, hYC⟩
      obtain ⟨c, hcC, hcY⟩ := Finset.exists_of_ssubset hYC'
      have hcZ : c ∈ Z := by
        have : c ∈ Y ∪ Z := hu ▸ Finset.mem_union_left D hcC
        exact (Finset.mem_union.mp this).resolve_left hcY
      obtain ⟨d, hd⟩ := hDn
      have hdZ : d ∈ Z := by
        have : d ∈ Y ∪ Z := hu ▸ Finset.mem_union_right C hd
        exact (Finset.mem_union.mp this).resolve_left fun hdY =>
          Finset.disjoint_left.mp hCD (h hdY) hd
      rcases hlam Z hZ C hC with h' | h' | h'
      · exact Finset.disjoint_left.mp hCD (h' hdZ) hd
      · obtain ⟨y, hy⟩ := (hH'.2.1 Y (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hYC, hY⟩))).1
        exact Finset.disjoint_left.mp hYZ hy (h' (h hy))
      · exact Finset.disjoint_left.mp h' hcZ hcC
    · -- `C ⊊ Y`: then `Y ⊇ C ∪ D`, so `Z` is empty
      have hCY : C ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨h, hYC.symm⟩
      have := parent Y hY hCY
      obtain ⟨z, hz⟩ := (hH'.2.1 Z (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hZC, hZ⟩))).1
      exact Finset.disjoint_left.mp hYZ (this (hZs hz)) hz
    · -- `Y ⊆ D`: then `Z ⊇ C`, `Z ≠ C`, so `Z ⊇ C ∪ D` and `Y` is empty
      have hCZ : C ⊆ Z := by
        intro c hc
        have : c ∈ Y ∪ Z := hu ▸ Finset.mem_union_left D hc
        exact (Finset.mem_union.mp this).resolve_left fun hcY => Finset.disjoint_left.mp h hcY hc
      have := parent Z hZ (Finset.ssubset_iff_subset_ne.mpr ⟨hCZ, hZC.symm⟩)
      obtain ⟨y, hy⟩ := (hH'.2.1 Y (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hYC, hY⟩))).1
      exact Finset.disjoint_left.mp hYZ hy (this (hYs hy))
  -- so one part is `C'`, and the other is a member `Y ≠ C` of `H` with `C' = (C ∪ D) \ Y`
  have main : ∀ Y ∈ H, Y ≠ C → Disjoint C' Y → C' ∪ Y = C ∪ D → C' = A ∪ D ∨ C' = B ∪ D := by
    intro Y hY hYC hd hu
    have hYn : Y.Nonempty := (hH'.2.1 Y (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hYC, hY⟩))).1
    have hC'eq : C' = (C ∪ D) \ Y := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hu ▸ Finset.mem_union_left Y hx,
          Finset.disjoint_left.mp hd hx⟩
      · intro hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hu ▸ hx1)).resolve_right hx2
    have hYs : Y ⊆ C ∪ D := hu ▸ Finset.subset_union_right
    have hC'n : C'.Nonempty := (hH'.2.1 C' (Finset.mem_insert_self _ _)).1
    have hAC : A ≠ C := fun e => by
      obtain ⟨b, hb⟩ := hBn
      exact Finset.disjoint_left.mp hAB (e ▸ hABC ▸ Finset.mem_union_right A hb) hb
    have hBC : B ≠ C := fun e => by
      obtain ⟨a, ha⟩ := hAn
      exact Finset.disjoint_left.mp hAB ha (e ▸ hABC ▸ Finset.mem_union_left B ha)
    have lA := hH'.2.2.2.1 C' (Finset.mem_insert_self _ _) A
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hAC, hA⟩))
    have lB := hH'.2.2.2.1 C' (Finset.mem_insert_self _ _) B
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBC, hB⟩))
    -- if `Y` lies in one child `E`, then `Y = E` and `C'` is the other child with `D`
    have child : ∀ E F : Finset X, E.Nonempty → F.Nonempty → Disjoint E F → E ∪ F = C →
        (C' ⊆ E ∨ E ⊆ C' ∨ Disjoint C' E) → Y ⊆ E → C' = F ∪ D := by
      intro E F hEn hFn hEF hEFC lE hYE
      have hDC' : D ⊆ C' := by
        intro d hd
        rw [hC'eq]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right C hd, fun hdY => ?_⟩
        exact Finset.disjoint_left.mp hCD (hEFC ▸ Finset.mem_union_left F (hYE hdY)) hd
      have hYE' : Y = E := by
        rcases lE with h1 | h1 | h1
        · obtain ⟨d, hd⟩ := hDn
          have := h1 (hDC' hd)
          exact absurd (hEFC ▸ Finset.mem_union_left F this) (Finset.disjoint_left.mp hCD.symm hd)
        · obtain ⟨y, hy⟩ := hYn
          have : y ∈ C' := h1 (hYE hy)
          rw [hC'eq] at this
          exact absurd hy (Finset.mem_sdiff.mp this).2
        · apply Finset.Subset.antisymm hYE
          intro e he
          by_contra heY
          have : e ∈ C' := by
            rw [hC'eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left D (hEFC ▸ Finset.mem_union_left F he),
              heY⟩
          exact Finset.disjoint_left.mp h1 this he
      rw [hC'eq, hYE', ← hEFC]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxE⟩
        · exact absurd hx hxE
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨Or.inl (Or.inr hx), Finset.disjoint_right.mp hEF hx⟩
        · refine ⟨Or.inr hx, fun hxE => ?_⟩
          exact Finset.disjoint_left.mp hCD (hEFC ▸ Finset.mem_union_left F hxE) hx
    rcases hlam Y hY C hC with h | h | h
    · -- `Y ⊊ C`: `Y` lies in `A` or in `B`
      have hYAB : Y ⊆ A ∪ B := hABC ▸ h
      rcases hlam Y hY A hA with h1 | h1 | h1
      · exact Or.inr (child A B hAn hBn hAB hABC lA h1)
      · rcases hlam Y hY B hB with h2 | h2 | h2
        · obtain ⟨a, ha⟩ := hAn
          exact absurd (h2 (h1 ha)) (Finset.disjoint_left.mp hAB ha)
        · exact absurd (Finset.Subset.antisymm h (hABC ▸ Finset.union_subset h1 h2)) hYC
        · have hYA : Y ⊆ A := fun y hy =>
            (Finset.mem_union.mp (hYAB hy)).resolve_right (Finset.disjoint_left.mp h2 hy)
          exact Or.inr (child A B hAn hBn hAB hABC lA hYA)
      · have hYB : Y ⊆ B := fun y hy =>
          (Finset.mem_union.mp (hYAB hy)).resolve_left (Finset.disjoint_left.mp h1 hy)
        exact Or.inl (child B A hBn hAn hAB.symm (by rw [Finset.union_comm]; exact hABC) lB hYB)
    · -- `C ⊊ Y`: then `Y ⊇ C ∪ D` and `C'` is empty
      have hP' := parent Y hY (Finset.ssubset_iff_subset_ne.mpr ⟨h, hYC.symm⟩)
      obtain ⟨x, hx⟩ := hC'n
      have hx' := hx
      rw [hC'eq] at hx'
      exact absurd (hP' (Finset.mem_sdiff.mp hx').1) (Finset.mem_sdiff.mp hx').2
    · -- `Y ⊆ D`: then `C ⊆ C'`
      exfalso
      apply hinc
      right; left
      intro c hc
      rw [hC'eq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left D hc, fun hcY =>
        Finset.disjoint_left.mp h hcY hc⟩
  rcases Finset.mem_insert.mp hX1 with h1 | h1 <;> rcases Finset.mem_insert.mp hX2 with h2 | h2
  · subst h1; subst h2
    exact absurd hX12 (Finset.not_disjoint_iff.mpr ⟨_, hX1n.choose_spec, hX1n.choose_spec⟩)
  · subst h1
    obtain ⟨h2C, h2H⟩ := Finset.mem_erase.mp h2
    exact main X2 h2H h2C hX12 hXu
  · subst h2
    obtain ⟨h1C, h1H⟩ := Finset.mem_erase.mp h1
    exact main X1 h1H h1C hX12.symm (by rw [Finset.union_comm]; exact hXu)
  · obtain ⟨h1C, h1H⟩ := Finset.mem_erase.mp h1
    obtain ⟨h2C, h2H⟩ := Finset.mem_erase.mp h2
    exact (key X1 h1H X2 h2H h1C h2C hX12 hXu).elim

end Exchange

section Swap

variable {X : Type} [Fintype X] [DecidableEq X]

/- The nni operation on the edge `uv` that exchanges the arm at `b` (the one containing the
taxon `a`) with the arm at `x` adds the cluster `side(v, x) ∪ side(u, d)` and removes
`side(u, v)`; so a tree with that cluster set is one nni step away. -/
private theorem swap_step {T U : UnrootedBinaryTree X} (a : X) {u v b d x y : T.V}
    (huv : T.G.Adj u v) (hu : T.G.degree u ≠ 1) (hv : T.G.degree v ≠ 1)
    (hub : T.G.Adj u b) (hud : T.G.Adj u d) (hbv : b ≠ v) (hdv : d ≠ v) (hdb : d ≠ b)
    (coverU : ∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d)
    (hvx : T.G.Adj v x) (hvy : T.G.Adj v y) (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y)
    (coverV : ∀ z, T.G.Adj v z → z = u ∨ z = x ∨ z = y)
    (ha : a ∈ edgeSide T u b)
    (hU : clusterSet U a = insert (edgeSide T v x ∪ edgeSide T u d)
      ((clusterSet T a).erase (edgeSide T u v))) : NNIDistance.IsNNIStep T U := by
  classical
  have hm : Move T.G u v b x := ⟨huv, hub, hvx, hbv, hxu⟩
  have hbin := hm.binary (binary_leafAt T)
  set W := treeOf T hbin with hWdef
  have step : NNIDistance.IsNNIStep T W :=
    ⟨u, v, b, x, huv, hu, hv, hub, hbv, hvx, hxu, Iso.refl, fun _ => rfl⟩
  -- the arms keep their sides
  have ne1 : s(u, v) ≠ s(v, x) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact huv.ne h1
    · exact hxu h1.symm
  have ne2 : s(u, v) ≠ s(u, d) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hdv h1.symm
    · exact huv.ne h1.symm
  have mvx := moved_side huv hub hbv hvx hxu (U := W) Iso.refl (fun _ => rfl) hvx ne1
  have mud := moved_side huv hub hbv hvx hxu (U := W) Iso.refl (fun _ => rfl) hud ne2
  have r1 : relocate u v b x v x = u := by simp [relocate, huv.ne.symm]
  have r2 : relocate u v b x x v = x := by simp [relocate, hxu, hvx.ne.symm]
  have r3 : relocate u v b x u d = u := by simp [relocate, hdb, huv.ne]
  have r4 : relocate u v b x d u = d := by simp [relocate, hud.ne.symm, hdv]
  rw [r1, r2] at mvx
  rw [r3, r4] at mud
  change W.G.Adj u x ∧ edgeSide T v x = edgeSide W u x at mvx
  change W.G.Adj u d ∧ edgeSide T u d = edgeSide W u d at mud
  -- the neighbours of `u` after the operation
  have adjW : ∀ z : T.V, (nniSwap T.G u v b x).Adj u z ↔ z = v ∨ z = x ∨ z = d := by
    intro z
    have := @swap_adj T.V T.G u v b x u z
    rw [this]
    have hc := coverU z
    have hvu := huv.ne.symm
    have hxv := hvx.ne.symm
    have hbu := hub.ne.symm
    have hdu := hud.ne.symm
    constructor
    · intro h
      grind [Sym2.eq_iff]
    · intro h
      rcases h with h | h | h
      · left; refine ⟨h ▸ huv, ?_, ?_⟩ <;> grind [Sym2.eq_iff]
      · right; grind [Sym2.eq_iff]
      · left; refine ⟨h ▸ hud, ?_, ?_⟩ <;> grind [Sym2.eq_iff]
  have hdegW : W.G.degree u ≠ 1 := by
    have h1 := ncard_swap (G := T.G) T.isTree.isAcyclic hm u
    change (nniSwap T.G u v b x).degree u ≠ 1
    rw [← ncard_neighborSet, h1, ncard_neighborSet]
    exact hu
  have wuv : W.G.Adj u v := (adjW v).mpr (Or.inl rfl)
  have wux : W.G.Adj u x := (adjW x).mpr (Or.inr (Or.inl rfl))
  have wud : W.G.Adj u d := (adjW d).mpr (Or.inr (Or.inr rfl))
  have hcentral := central_union (T := W) hdegW wuv wux wud hvx.ne.symm hdv
    (fun z hz => (adjW z).mp hz)
  set N := edgeSide T v x ∪ edgeSide T u d with hN
  set C := edgeSide T u v with hC
  have hNW : N = edgeSide W v u := by rw [hN, mvx.2, mud.2, hcentral]
  -- where the taxon `a` lies
  have hvC : edgeSide T v x ∪ edgeSide T v y = C :=
    central_union hv huv.symm hvx hvy hxu hyu coverV
  have dCb : Disjoint C (edgeSide T u b) := arms_disjoint huv hub hbv.symm
  have dCd : Disjoint C (edgeSide T u d) := arms_disjoint huv hud hdv.symm
  have dbd : Disjoint (edgeSide T u b) (edgeSide T u d) := arms_disjoint hub hud hdb.symm
  have dxy : Disjoint (edgeSide T v x) (edgeSide T v y) := arms_disjoint hvx hvy hxy
  have haC : a ∉ C := fun h => Finset.disjoint_left.mp dCb h ha
  have haN : a ∉ N := by
    rw [hN, Finset.mem_union]
    rintro (h | h)
    · exact haC (hvC ▸ Finset.mem_union_left _ h)
    · exact Finset.disjoint_left.mp dbd ha h
  have hNmem : N ∈ clusterSet W a := cluster_of_side (hNW ▸ side_mem wuv.symm) haN
  have hCmem : C ∈ clusterSet T a := cluster_of_side (side_mem huv) haC
  have notLam : ¬ Laminar2 N C := by
    obtain ⟨p, hp⟩ := side_nonempty a hvx
    obtain ⟨q, hq⟩ := side_nonempty a hvy
    obtain ⟨r, hr⟩ := side_nonempty a hud
    rintro (h | h | h)
    · exact Finset.disjoint_left.mp dCd (h (Finset.mem_union_right _ hr)) hr
    · have hqN := h (hvC ▸ Finset.mem_union_right _ hq)
      rcases Finset.mem_union.mp hqN with h' | h'
      · exact Finset.disjoint_left.mp dxy h' hq
      · exact Finset.disjoint_left.mp dCd (hvC ▸ Finset.mem_union_right _ hq) h'
    · exact Finset.disjoint_left.mp h (Finset.mem_union_left _ hp)
        (hvC ▸ Finset.mem_union_left _ hp)
  have hNT : N ∉ clusterSet T a := fun h => notLam (laminar_of_mem T a h hCmem)
  obtain ⟨Y, hY, X', -, hW', -⟩ := exists_exchange_of_isNNIStep step a
  have hNX : N = X' := by
    rw [hW'] at hNmem
    rcases Finset.mem_insert.mp hNmem with h | h
    · exact h
    · exact absurd (Finset.mem_of_mem_erase h) hNT
  have hCY : C = Y := by
    by_contra hne
    have : C ∈ clusterSet W a := by
      rw [hW']; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hCmem⟩)
    exact notLam (laminar_of_mem W a hNmem this)
  have hWU : clusterSet W a = clusterSet U a := by rw [hW', hU, ← hNX, ← hCY]
  obtain ⟨e, he⟩ := iso_of_clusterSet_eq a hWU
  exact ⟨u, v, b, x, huv, hu, hv, hub, hbv, hvx, hxu, e, fun t => he t⟩

omit [Fintype X] [DecidableEq X] in
/- The unique neighbour of a vertex of degree one. -/
private theorem eq_of_degree_one {T : UnrootedBinaryTree X} {v u z : T.V} (h : T.G.degree v = 1)
    (hu : T.G.Adj v u) (hz : T.G.Adj v z) : z = u := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp ((T.G.card_neighborFinset_eq_degree v).trans h)
  have h1 : u ∈ T.G.neighborFinset v := (T.G.mem_neighborFinset v u).mpr hu
  have h2 : z ∈ T.G.neighborFinset v := (T.G.mem_neighborFinset v z).mpr hz
  rw [hw] at h1 h2
  exact (Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h1).symm

/- **Exchanges are nni steps.** If the clusters of `U` seen from `a` are those of `T` with one
cluster `C` of `T` replaced by a cluster `C'` that `T` lacks, then `U` is obtained from `T` by
one nni step. -/
private theorem isNNIStep_of_exchange {T U : UnrootedBinaryTree X} (a : X) {C C' : Finset X}
    (hC : C ∈ clusterSet T a) (hC' : C' ∉ clusterSet T a)
    (hU : clusterSet U a = insert C' ((clusterSet T a).erase C)) : NNIDistance.IsNNIStep T U := by
  classical
  have hHU := isBinaryHierarchy_clusterSet U a
  have hHT := isBinaryHierarchy_clusterSet T a
  have hCfull : C ≠ Finset.univ.erase a := by
    intro h
    have := hHU.1
    rw [hU] at this
    rcases Finset.mem_insert.mp this with h' | h'
    · exact hC' (h' ▸ hHT.1)
    · exact (Finset.mem_erase.mp h').1 h.symm
  have hCsing : ∀ t, C ≠ {t} := by
    intro t h
    have hta : t ≠ a := by
      intro e
      have := notMem_of_mem_clusterSet T a hC
      rw [h, e] at this
      simp at this
    have ht : t ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩
    have hmem := hHU.2.2.1 t ht
    rw [hU] at hmem
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact hC' (h' ▸ hHT.2.2.1 t ht)
    · exact (Finset.mem_erase.mp h').1 h.symm
  have haC : a ∉ C := notMem_of_mem_clusterSet T a hC
  -- the vertex of `C` and its neighbour towards `a`
  obtain ⟨v, hvC⟩ : ∃ v, cluster T a v = C := by simpa [clusterSet] using hC
  have hva : v ≠ (T.label a : T.V) := by
    intro h
    apply hCfull
    rw [← hvC, h]
    ext x
    simp [cluster]
  obtain ⟨u, hvu, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hva
  have huv : T.G.Adj u v := hvu.symm
  have hCe : C = edgeSide T u v := by rw [← hvC]; exact cluster_eq_edgeSide T a huv (by omega)
  -- neither end is a leaf
  have hv : T.G.degree v ≠ 1 := by
    intro h1
    obtain ⟨t, ht⟩ : ∃ t, (T.label t : T.V) = v := ⟨T.label.symm ⟨v, h1⟩, by simp⟩
    apply hCsing t
    apply Finset.eq_singleton_iff_unique_mem.mpr
    have mem : ∀ x ∈ C, x = t := by
      intro x hx
      rw [hCe] at hx
      by_contra hxt
      have hne : v ≠ (T.label x : T.V) := by
        rw [← ht]; exact fun e => hxt (T.label.injective (Subtype.ext e)).symm
      obtain ⟨z, ⟨hz, hzs⟩, -⟩ := toward_unique T.isTree hne
      rw [eq_of_degree_one h1 hvu hz] at hzs
      have := mem_side.mp hx
      simp only [shore, Set.mem_ofPred_eq] at hzs this
      omega
    obtain ⟨y, hy⟩ := (hHT.2.1 C hC).1
    exact ⟨(mem y hy) ▸ hy, mem⟩
  have hu : T.G.degree u ≠ 1 := by
    intro h1
    obtain ⟨t, ht⟩ : ∃ t, (T.label t : T.V) = u := ⟨T.label.symm ⟨u, h1⟩, by simp⟩
    have big : ∀ x, x ≠ t → x ∈ C := by
      intro x hxt
      have hne : u ≠ (T.label x : T.V) := by
        rw [← ht]; exact fun e => hxt (T.label.injective (Subtype.ext e)).symm
      obtain ⟨z, ⟨hz, hzs⟩, -⟩ := toward_unique T.isTree hne
      rw [eq_of_degree_one h1 huv hz] at hzs
      rw [hCe]
      exact mem_side.mpr hzs
    have hat : a = t := by
      by_contra h
      exact haC (big a h)
    apply hCfull
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx e; exact haC (e ▸ hx)
    · intro hx; exact big x (hat ▸ hx)
  -- the arms at `v`
  have hn3 : ∀ w : T.V, T.G.degree w ≠ 1 → ∀ w', T.G.Adj w w' → ∃ c, T.G.Adj w c ∧ c ≠ w' := by
    intro w hw w' hww'
    have h3 := T.degree_eq_three w hw
    have : ((T.G.neighborFinset w).erase w').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((T.G.mem_neighborFinset w w').mpr hww'),
        T.G.card_neighborFinset_eq_degree, h3]
      omega
    obtain ⟨c, hc⟩ := this
    obtain ⟨hcw', hcn⟩ := Finset.mem_erase.mp hc
    exact ⟨c, (T.G.mem_neighborFinset w c).mp hcn, hcw'⟩
  obtain ⟨c, hvc, hcu⟩ := hn3 v hv u hvu
  obtain ⟨e, heu, hec, hve, coverV⟩ := third_arm hv hvu hvc hcu
  obtain ⟨y1, huy1, hy1v⟩ := hn3 u hu v huv
  obtain ⟨y2, hy2v, hy21, huy2, coverU⟩ := third_arm hu huv huy1 hy1v
  have hcomp : edgeSide T u y1 ∪ edgeSide T u y2 = Cᶜ := by
    rw [central_union hu huv huy1 huy2 hy1v hy2v coverU, hCe, compl_edgeSide T huv]
  have haY : a ∈ edgeSide T u y1 ∪ edgeSide T u y2 := by
    rw [hcomp]; exact Finset.mem_compl.mpr haC
  -- the general step, once the arm at `u` containing `a` is named `b`
  have general : ∀ b d : T.V, T.G.Adj u b → T.G.Adj u d → b ≠ v → d ≠ v → d ≠ b →
      (∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d) → a ∈ edgeSide T u b →
      NNIDistance.IsNNIStep T U := by
    intro b d hub hud hbv hdv hdb cover hab
    have dCb : Disjoint C (edgeSide T u b) := hCe ▸ arms_disjoint huv hub hbv.symm
    have dCd : Disjoint C (edgeSide T u d) := hCe ▸ arms_disjoint huv hud hdv.symm
    have dbd : Disjoint (edgeSide T u b) (edgeSide T u d) := arms_disjoint hub hud hdb.symm
    have hbd : edgeSide T u b ∪ edgeSide T u d = Cᶜ := by
      rw [central_union hu huv hub hud hbv hdv cover, hCe, compl_edgeSide T huv]
    have hvCe : edgeSide T v c ∪ edgeSide T v e = C := by
      rw [hCe]; exact central_union hv hvu hvc hve hcu heu coverV
    have hPar : C ∪ edgeSide T u d = edgeSide T b u := by
      rw [← compl_edgeSide T hub]
      ext x
      simp only [Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro (h | h) hb
        · exact Finset.disjoint_left.mp dCb h hb
        · exact Finset.disjoint_left.mp dbd hb h
      · intro hb
        by_cases hx : x ∈ C
        · exact Or.inl hx
        · have : x ∈ Cᶜ := Finset.mem_compl.mpr hx
          rw [← hbd, Finset.mem_union] at this
          exact Or.inr (this.resolve_left hb)
    have haA : a ∉ edgeSide T v c := fun h => haC (hvCe ▸ Finset.mem_union_left _ h)
    have haB : a ∉ edgeSide T v e := fun h => haC (hvCe ▸ Finset.mem_union_right _ h)
    have haD : a ∉ edgeSide T u d := fun h => Finset.disjoint_left.mp dbd hab h
    have haP : a ∉ C ∪ edgeSide T u d := by
      rw [hPar, ← compl_edgeSide T hub, Finset.mem_compl, not_not]; exact hab
    have hinc : ¬ (C' ⊆ C ∨ C ⊆ C' ∨ Disjoint C' C) := by
      intro hl
      have hC'U : C' ∈ clusterSet U a := hU ▸ Finset.mem_insert_self _ _
      refine hC' (mem_of_laminar T a (hHU.2.1 C' hC'U).1 (hHU.2.1 C' hC'U).2 fun D hD => ?_)
      by_cases hDC : D = C
      · exact hDC ▸ hl
      · exact laminar_of_mem U a hC'U
          (hU ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hD⟩))
    have shape := exchange_shape (hU ▸ hHU) hHT.2.2.2.1 hinc hC
      (cluster_of_side (side_mem hvc) haA) (cluster_of_side (side_mem hve) haB)
      (cluster_of_side (side_mem hud) haD) (cluster_of_side (hPar ▸ side_mem hub.symm) haP)
      (arms_disjoint hvc hve hec.symm) hvCe dCd
      (side_nonempty a hvc) (side_nonempty a hve) (side_nonempty a hud)
    rcases shape with h | h
    · refine swap_step a huv hu hv hub hud hbv hdv hdb cover hvc hve hcu heu hec.symm coverV hab ?_
      rw [hU, h, hCe]
    · refine swap_step a huv hu hv hub hud hbv hdv hdb cover hve hvc heu hcu hec ?_ hab ?_
      · intro z hz
        rcases coverV z hz with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl h')
      · rw [hU, h, hCe]
  rcases Finset.mem_union.mp haY with h | h
  · exact general y1 y2 huy1 huy2 hy1v hy2v hy21 coverU h
  · refine general y2 y1 huy2 huy1 hy2v hy1v hy21.symm ?_ h
    intro z hz
    rcases coverU z hz with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')

end Swap

section Paths

variable {X : Type} [Fintype X] [DecidableEq X]

/- **Paths of cluster sets.** A sequence of `k` exchanges of one cluster for a new one, through
binary hierarchies on the taxa other than `a`, from the clusters of `T₁` to those of `T₂`, gives
nni distance at most `k`. -/
theorem nniDistanceAtMost_of_exchanges {T₁ T₂ : UnrootedBinaryTree X} (a : X) (k : ℕ)
    (F : ℕ → Finset (Finset X)) (hF : ∀ j ≤ k, IsBinaryHierarchy (Finset.univ.erase a) (F j))
    (h0 : F 0 = clusterSet T₁ a) (hk : F k = clusterSet T₂ a)
    (hstep : ∀ j < k, ∃ C ∈ F j, ∃ C' ∉ F j, F (j + 1) = insert C' ((F j).erase C)) :
    NNIDistance.NNIDistanceAtMost T₁ T₂ k := by
  classical
  have hex : ∀ j : Fin (k + 1), ∃ T : UnrootedBinaryTree X, clusterSet T a = F j :=
    fun j => exists_clusterSet_eq a _ (hF j (Nat.lt_succ_iff.mp j.isLt))
  choose S hS using hex
  refine ⟨k, S, le_rfl, iso_of_clusterSet_eq a (by rw [hS, ← h0]; rfl), fun j => ?_,
    iso_of_clusterSet_eq a (by rw [hS]; exact hk)⟩
  obtain ⟨C, hC, C', hC', he⟩ := hstep j j.isLt
  have e1 : clusterSet (S j.castSucc) a = F j := hS _
  have e2 : clusterSet (S j.succ) a = F (j + 1) := hS _
  exact isNNIStep_of_exchange a (e1 ▸ hC) (e1 ▸ hC') (by rw [e2, e1, he])

end Paths

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
