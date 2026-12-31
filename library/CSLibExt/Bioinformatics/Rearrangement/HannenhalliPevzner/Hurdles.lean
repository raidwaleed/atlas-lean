/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Family
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Ring.Parity

/-!
# Hurdles and fortresses of a noncrossing family

For a noncrossing family `𝒰` of blocks, the leaves are the blocks separating no two others, a
superhurdle is a leaf whose removal turns a non-leaf into a leaf, and the family is a fortress
when its number of leaves is odd and all its leaves are superhurdles. The quantity `tau` is the
number of leaves, plus one for a fortress. It is the least cost of clearing the family by moves
that delete one block (cost one) or all the blocks between two blocks (cost two): `tau_le_of_clr`
and `exists_clr`. This is the cover of the tree of unoriented components of Theorem 3 of the
reference below; here the tree is the separation relation `Sep` of `Family`, and the proof of both
bounds is derived from its tree properties.

## References

* [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
  (Theorem 3)][bergeron2004]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {α : Type*} (P : α → Finset ℕ)

/-- `U` is a leaf of `𝒰`: it separates no two other members. -/
def IsLeaf (𝒰 : Finset α) (U : α) : Prop :=
  U ∈ 𝒰 ∧ ¬ ∃ V ∈ 𝒰, ∃ W ∈ 𝒰, V ≠ U ∧ W ≠ U ∧ Sep P U V W

open Classical in
/-- The leaves of `𝒰`. -/
noncomputable def leaves (𝒰 : Finset α) : Finset α := 𝒰.filter (IsLeaf P 𝒰)

variable [DecidableEq α] in
/-- `U` is a superhurdle of `𝒰`: a leaf whose removal makes a non-leaf a leaf. -/
def IsSuper (𝒰 : Finset α) (U : α) : Prop :=
  IsLeaf P 𝒰 U ∧ ∃ V ∈ 𝒰, ¬ IsLeaf P 𝒰 V ∧ IsLeaf P (𝒰.erase U) V

variable [DecidableEq α] in
/-- `𝒰` is a fortress: an odd number of leaves, all of them superhurdles. -/
def IsFort (𝒰 : Finset α) : Prop :=
  Odd (leaves P 𝒰).card ∧ ∀ U, IsLeaf P 𝒰 U → IsSuper P 𝒰 U

open Classical in
variable [DecidableEq α] in
/-- The number of leaves, plus one for a fortress. -/
noncomputable def tau (𝒰 : Finset α) : ℕ := (leaves P 𝒰).card + if IsFort P 𝒰 then 1 else 0

variable {P}

theorem mem_leaves {𝒰 : Finset α} {U : α} : U ∈ leaves P 𝒰 ↔ IsLeaf P 𝒰 U := by
  classical exact Finset.mem_filter.trans (and_iff_right_of_imp And.left)

theorem IsLeaf.mem {𝒰 : Finset α} {U : α} (h : IsLeaf P 𝒰 U) : U ∈ 𝒰 := h.1

/-- Leaves persist in subfamilies. -/
theorem IsLeaf.mono {𝒰 𝒰₁ : Finset α} {U : α} (h : IsLeaf P 𝒰 U) (hsub : 𝒰₁ ⊆ 𝒰) (hU : U ∈ 𝒰₁) :
    IsLeaf P 𝒰₁ U :=
  ⟨hU, fun ⟨V, hV, W, hW, h1, h2, h3⟩ => h.2 ⟨V, hsub hV, W, hsub hW, h1, h2, h3⟩⟩

variable {𝒲 : Finset α}

section Tree

variable (hW : NCFam P 𝒲) {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲)
include hW h𝒰

/-- With a root `R`, a member other than `R` is a leaf exactly when it separates no member from the
root. -/
theorem isLeaf_iff_root {R V : α} (hR : R ∈ 𝒰) (hV : V ∈ 𝒰) (hVR : V ≠ R) :
    IsLeaf P 𝒰 V ↔ ∀ W ∈ 𝒰, ¬ Sep P V W R := by
  constructor
  · intro h W hWm hs
    exact h.2 ⟨W, hWm, R, hR, (Ne.symm hs.1), hVR.symm, hs⟩
  · intro h
    refine ⟨hV, fun ⟨X, hX, Y, hY, hXV, hYV, hs⟩ => ?_⟩
    have h1 := h X hX
    have h2 : ¬ Sep P V R Y := fun hc => h Y hY (sep_symm hc)
    exact not_sep_trans hW (h𝒰 hV) (h𝒰 hX) (h𝒰 hR) (h𝒰 hY) (Ne.symm hXV) hVR (Ne.symm hYV) h1 h2 hs

open Classical in
/-- The members separated from the root `R` by `V`. -/
noncomputable def desc (𝒰 : Finset α) (R V : α) : Finset α := 𝒰.filter fun W => Sep P V W R

omit hW h𝒰 in
theorem mem_desc {𝒰 : Finset α} {R V W : α} : W ∈ desc (P := P) 𝒰 R V ↔ W ∈ 𝒰 ∧ Sep P V W R := by
  classical exact Finset.mem_filter

/-- A non-leaf other than the root has a leaf that it separates from the root. -/
theorem exists_leaf_below {R K : α} (hR : R ∈ 𝒰) (hK : K ∈ 𝒰) (hKR : K ≠ R)
    (hnl : ¬ IsLeaf P 𝒰 K) : ∃ D, IsLeaf P 𝒰 D ∧ Sep P K D R := by
  have hne : (desc (P := P) 𝒰 R K).Nonempty := by
    rw [isLeaf_iff_root hW h𝒰 hR hK hKR] at hnl
    push Not at hnl
    exact hnl.imp fun _ => mem_desc.mpr
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image _ (fun D => (desc (P := P) 𝒰 R D).card) hne
  obtain ⟨hD𝒰, hKD⟩ := mem_desc.mp hD
  refine ⟨D, ?_, hKD⟩
  rw [isLeaf_iff_root hW h𝒰 hR hD𝒰 (sep_ne hW (h𝒰 hK) (h𝒰 hD𝒰) hKD)]
  intro W hWm hs
  have hKW : Sep P K W R := sep_trans hW (h𝒰 hK) (h𝒰 hD𝒰) (h𝒰 hWm) (h𝒰 hR) hKD hs
  have hsub : desc (P := P) 𝒰 R W ⊆ desc (P := P) 𝒰 R D := fun X hX =>
    have ⟨hX𝒰, hX⟩ := mem_desc.mp hX
    mem_desc.mpr ⟨hX𝒰, sep_trans hW (h𝒰 hD𝒰) (h𝒰 hWm) (h𝒰 hX𝒰) (h𝒰 hR) hs hX⟩
  exact (hmin W (mem_desc.mpr ⟨hWm, hKW⟩)).not_gt (Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨W, mem_desc.mpr ⟨hWm, hs⟩, fun h => (mem_desc.mp h).2.1 rfl⟩)

variable [DecidableEq α] in
/-- A family with a member other than `R` has a leaf other than `R`. -/
theorem exists_leaf_ne {R : α} (hR : R ∈ 𝒰) (hne : (𝒰.erase R).Nonempty) :
    ∃ D, IsLeaf P 𝒰 D ∧ D ≠ R := by
  obtain ⟨V, hV⟩ := hne
  rw [Finset.mem_erase] at hV
  by_cases hl : IsLeaf P 𝒰 V
  · exact ⟨V, hl, hV.1⟩
  · obtain ⟨D, hD, hs⟩ := exists_leaf_below hW h𝒰 hR hV.2 hV.1 hl
    exact ⟨D, hD, sep_ne hW (h𝒰 hV.2) (h𝒰 hD.1) hs⟩

/-- A family with two members has two leaves. -/
theorem two_leaves (h2 : 2 ≤ 𝒰.card) : ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B := by
  classical
  have hn : 𝒰.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨R, hR⟩ := hn.nonempty
  obtain ⟨A, hA, -⟩ := exists_leaf_ne hW h𝒰 hR hn.erase_nonempty
  obtain ⟨B, hB, hBA⟩ := exists_leaf_ne hW h𝒰 hA.1 hn.erase_nonempty
  exact ⟨A, B, hA, hB, hBA.symm⟩

end Tree

section Path

variable (hW : NCFam P 𝒲)
include hW

/-- The middle one of three blocks on a branch separates the other two: if `L` is between `M` and
the root `A`, and `M` is between `U` and `A`, then `M` separates `L` from `U`. -/
theorem sep_mid {L M U A : α} (hL : L ∈ 𝒲) (hM : M ∈ 𝒲) (hU : U ∈ 𝒲) (hA : A ∈ 𝒲)
    (h1 : Sep P L M A) (h2 : Sep P M U A) : Sep P M L U := by
  by_contra hc
  have h3 : ¬ Sep P M L A := sep_asymm hW hL hM hA h1
  have h4 : ¬ Sep P M U L := fun h => hc (sep_symm h)
  exact not_sep_trans hW hM hU hL hA h2.1 (Ne.symm h1.1) h2.2.1 h4 h3 h2

open Classical in
/-- The blocks of `𝒲` between `A` and `B`, with `A` and `B`. -/
noncomputable def pathSet (P : α → Finset ℕ) (𝒲 : Finset α) (A B : α) : Finset α :=
  𝒲.filter fun K => K = A ∨ K = B ∨ Sep P K A B

omit hW in
theorem mem_pathSet {A B K : α} :
    K ∈ pathSet P 𝒲 A B ↔ K ∈ 𝒲 ∧ (K = A ∨ K = B ∨ Sep P K A B) := by
  classical exact Finset.mem_filter

omit hW in
/-- A block `K` of `𝒲` on the path between `A` and `B`, other than `A`, is `B` or separates `B`
from `A`. -/
private theorem eq_or_sep_of_mem_pathSet {A B K : α} (hK : K ∈ pathSet P 𝒲 A B) (hKA : K ≠ A) :
    K = B ∨ Sep P K B A :=
  ((mem_pathSet.mp hK).2.resolve_left hKA).imp_right sep_symm

/-- Two distinct blocks other than `A` on the path from the root `A` to `B` are comparable: one
separates the other from `A`. -/
theorem path_cmp {A B K K' : α} (hA : A ∈ 𝒲) (hB : B ∈ 𝒲) (hK : K ∈ pathSet P 𝒲 A B)
    (hK' : K' ∈ pathSet P 𝒲 A B) (hKA : K ≠ A) (hK'A : K' ≠ A) (hne : K ≠ K') :
    Sep P K K' A ∨ Sep P K' K A := by
  rcases eq_or_sep_of_mem_pathSet hK hKA with rfl | s1
  · exact Or.inr ((eq_or_sep_of_mem_pathSet hK' hK'A).resolve_left hne.symm)
  rcases eq_or_sep_of_mem_pathSet hK' hK'A with rfl | s2
  · exact Or.inl s1
  exact (sep_chain hW (mem_pathSet.mp hK).1 (mem_pathSet.mp hK').1 hB hA s1 s2).resolve_left hne

/-- **Blocks on a path form a chain**: among three blocks on the path between `A` and `B`, one
separates the other two. -/
theorem path_triple {A B K1 K2 K3 : α} (hA : A ∈ 𝒲) (hB : B ∈ 𝒲) (h1 : K1 ∈ pathSet P 𝒲 A B)
    (h2 : K2 ∈ pathSet P 𝒲 A B) (h3 : K3 ∈ pathSet P 𝒲 A B) (d12 : K1 ≠ K2) (d13 : K1 ≠ K3)
    (d23 : K2 ≠ K3) : Sep P K1 K2 K3 ∨ Sep P K2 K1 K3 ∨ Sep P K3 K1 K2 := by
  -- `X` comes before `Y` on the path from `A`: `X` is `A` or separates `Y` from `A`
  have cmp : ∀ {X Y : α}, X ∈ pathSet P 𝒲 A B → Y ∈ pathSet P 𝒲 A B → X ≠ Y →
      Y ≠ A ∧ (X = A ∨ Sep P X Y A) ∨ X ≠ A ∧ (Y = A ∨ Sep P Y X A) := by
    intro X Y hX hY hne
    by_cases hXA : X = A
    · exact Or.inl ⟨fun e => hne (hXA.trans e.symm), Or.inl hXA⟩
    by_cases hYA : Y = A
    · exact Or.inr ⟨hXA, Or.inl hYA⟩
    exact (path_cmp hW hA hB hX hY hXA hYA hne).imp (⟨hYA, Or.inr ·⟩) (⟨hXA, Or.inr ·⟩)
  -- of three blocks that come in the order `L`, `M`, `U`, the middle one separates the other two
  have mid : ∀ {L M U : α}, L ∈ pathSet P 𝒲 A B → M ∈ pathSet P 𝒲 A B → U ∈ pathSet P 𝒲 A B →
      M ≠ A ∧ (L = A ∨ Sep P L M A) → U ≠ A ∧ (M = A ∨ Sep P M U A) → Sep P M L U := by
    rintro L M U hL hM hU ⟨hMA, rfl | s⟩ ⟨-, t⟩
    · exact sep_symm (t.resolve_left hMA)
    · exact sep_mid hW (mem_pathSet.mp hL).1 (mem_pathSet.mp hM).1 (mem_pathSet.mp hU).1 hA s
        (t.resolve_left hMA)
  rcases cmp h1 h2 d12 with c12 | c12 <;> rcases cmp h2 h3 d23 with c23 | c23
  · exact Or.inr (Or.inl (mid h1 h2 h3 c12 c23))
  · rcases cmp h1 h3 d13 with c13 | c13
    · exact Or.inr (Or.inr (mid h1 h3 h2 c13 c23))
    · exact Or.inl (sep_symm (mid h3 h1 h2 c13 c12))
  · rcases cmp h1 h3 d13 with c13 | c13
    · exact Or.inl (mid h2 h1 h3 c12 c13)
    · exact Or.inr (Or.inr (sep_symm (mid h2 h3 h1 c23 c13)))
  · exact Or.inr (Or.inl (sep_symm (mid h3 h2 h1 c23 c12)))

end Path

section Bound

variable [DecidableEq α] {𝒰 : Finset α}

/-- A leaf of `𝒰` outside `S` is a leaf of `𝒰 \ S`. -/
private theorem leaves_sdiff_subset {𝒰 S : Finset α} : leaves P 𝒰 \ S ⊆ leaves P (𝒰 \ S) := by
  intro x hx
  rw [Finset.mem_sdiff, mem_leaves] at hx
  exact mem_leaves.mpr (hx.1.mono Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨hx.1.1, hx.2⟩))

/-- A leaf of `𝒰` other than `X` is a leaf of `𝒰.erase X`. -/
private theorem leaves_erase_subset {𝒰 : Finset α} {X : α} :
    (leaves P 𝒰).erase X ⊆ leaves P (𝒰.erase X) := by
  simpa only [Finset.sdiff_singleton_eq_erase] using leaves_sdiff_subset (P := P) (S := {X})

/-- No three leaves lie in a set whose members form a chain. -/
theorem card_leaves_inter_le {S : Finset α}
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y) : (leaves P 𝒰 ∩ S).card ≤ 2 := by
  by_contra hc
  rw [not_le, Finset.two_lt_card_iff] at hc
  obtain ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩ := hc
  rw [Finset.mem_inter, mem_leaves] at hX hY hZ
  rcases hchain X hX.2 Y hY.2 Z hZ.2 hXY hXZ hYZ with h | h | h
  · exact hX.1.2 ⟨Y, hY.1.1, Z, hZ.1.1, Ne.symm hXY, Ne.symm hXZ, h⟩
  · exact hY.1.2 ⟨X, hX.1.1, Z, hZ.1.1, hXY, Ne.symm hYZ, h⟩
  · exact hZ.1.2 ⟨X, hX.1.1, Y, hY.1.1, hXZ, hYZ, h⟩

theorem tau_ge_card (𝒰 : Finset α) : (leaves P 𝒰).card ≤ tau P 𝒰 := by
  unfold tau; omega

theorem not_fort_tau {𝒰 : Finset α} (h : ¬ IsFort P 𝒰) : tau P 𝒰 = (leaves P 𝒰).card := by
  unfold tau; simp [h]

theorem fort_tau {𝒰 : Finset α} (h : IsFort P 𝒰) : tau P 𝒰 = (leaves P 𝒰).card + 1 := by
  unfold tau; simp [h]

/-- Deleting two leaves of a fortress that lie in a chain, when no other leaf appears, leaves a
fortress: the other leaves keep their witnesses. -/
theorem fort_sdiff {𝒰 S : Finset α} (hF : IsFort P 𝒰)
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y)
    (hcard : (leaves P 𝒰 ∩ S).card = 2) (hEq : leaves P (𝒰 \ S) = leaves P 𝒰 \ S) :
    IsFort P (𝒰 \ S) := by
  have hsub : 𝒰 \ S ⊆ 𝒰 := Finset.sdiff_subset
  have hc := Finset.card_sdiff_add_card_inter (leaves P 𝒰) S
  obtain ⟨hodd, hsup⟩ := hF
  refine ⟨?_, fun C hC => ?_⟩
  · rw [Nat.odd_iff] at hodd ⊢
    rw [hEq]; omega
  · have hCmem : C ∈ leaves P 𝒰 \ S := hEq ▸ (mem_leaves.mpr hC)
    rw [Finset.mem_sdiff] at hCmem
    obtain ⟨hCΛ, hCS⟩ := hCmem
    obtain ⟨-, V, hV𝒰, hVnl, hVl⟩ := hsup C (mem_leaves.mp hCΛ)
    obtain ⟨C1, C2, hC1, hC2, hne⟩ := Finset.one_lt_card_iff.mp hcard.ge
    rw [Finset.mem_inter, mem_leaves] at hC1 hC2
    have hVS : V ∉ S := by
      intro hVS
      have n1 : V ≠ C1 := fun e => hVnl (e ▸ hC1.1)
      have n2 : V ≠ C2 := fun e => hVnl (e ▸ hC2.1)
      have n3 : C1 ≠ C := fun e => hCS (e ▸ hC1.2)
      have n4 : C2 ≠ C := fun e => hCS (e ▸ hC2.2)
      rcases hchain V hVS C1 hC1.2 C2 hC2.2 n1 n2 hne with h | h | h
      · exact hVl.2 ⟨C1, Finset.mem_erase.mpr ⟨n3, hC1.1.1⟩, C2,
          Finset.mem_erase.mpr ⟨n4, hC2.1.1⟩, Ne.symm n1, Ne.symm n2, h⟩
      · exact hC1.1.2 ⟨V, hV𝒰, C2, hC2.1.1, n1, hne.symm, h⟩
      · exact hC2.1.2 ⟨V, hV𝒰, C1, hC1.1.1, n2, hne, h⟩
    have hV' : V ∈ 𝒰 \ S := Finset.mem_sdiff.mpr ⟨hV𝒰, hVS⟩
    have hVC : V ≠ C := fun e => hVnl (e ▸ mem_leaves.mp hCΛ)
    refine ⟨hC, V, hV', fun hl => hVnl ?_, ?_⟩
    · have : V ∈ leaves P 𝒰 \ S := hEq ▸ (mem_leaves.mpr hl)
      exact mem_leaves.mp (Finset.mem_sdiff.mp this).1
    · exact hVl.mono (Finset.erase_subset_erase C hsub) (Finset.mem_erase.mpr ⟨hVC, hV'⟩)

/-- **Lower bound for deleting a chain.** Deleting a set of blocks that form a chain lowers `tau`
by at most two. -/
theorem tau_le_diff {𝒰 S : Finset α}
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y) : tau P 𝒰 ≤ tau P (𝒰 \ S) + 2 := by
  have ha := leaves_sdiff_subset (P := P) (𝒰 := 𝒰) (S := S)
  have hb := card_leaves_inter_le (P := P) (𝒰 := 𝒰) hchain
  have hc := Finset.card_sdiff_add_card_inter (leaves P 𝒰) S
  have hcard := Finset.card_le_card ha
  have hge := tau_ge_card (P := P) (𝒰 \ S)
  by_cases hF : IsFort P 𝒰
  · rw [fort_tau hF]
    by_cases hh : (leaves P 𝒰).card ≤ (leaves P (𝒰 \ S)).card + 1
    · omega
    · rw [fort_tau (fort_sdiff hF hchain (by omega)
        (Finset.eq_of_subset_of_card_le ha (by omega)).symm)]
      omega
  · rw [not_fort_tau hF]
    omega

/-- **Lower bound for deleting one block.** -/
theorem tau_le_erase (𝒰 : Finset α) (X : α) : tau P 𝒰 ≤ tau P (𝒰.erase X) + 1 := by
  have ha := leaves_erase_subset (P := P) (𝒰 := 𝒰) (X := X)
  have hcard := Finset.card_le_card ha
  have hcE := Finset.pred_card_le_card_erase (s := leaves P 𝒰) (a := X)
  have hge := tau_ge_card (P := P) (𝒰.erase X)
  by_cases hF : IsFort P 𝒰
  · rw [fort_tau hF]
    by_cases hXl : IsLeaf P 𝒰 X
    · obtain ⟨-, V, -, hVnl, hVl⟩ := hF.2 X hXl
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset ha).mpr
        ⟨V, mem_leaves.mpr hVl, fun h => hVnl (mem_leaves.mp (Finset.mem_of_mem_erase h))⟩)
      omega
    · rw [Finset.erase_eq_of_notMem (mt mem_leaves.mp hXl)] at hcard
      omega
  · rw [not_fort_tau hF]
    omega

end Bound

section Clear

variable [DecidableEq α] (P) (𝒲 : Finset α)

/-- `Clr P 𝒲 𝒰 k`: the family `𝒰` can be cleared with cost `k` by moves that delete one block of
`𝒲` (cost one) or all the blocks on the path between two blocks of `𝒲` (cost two). -/
inductive Clr : Finset α → ℕ → Prop
  | nil : Clr ∅ 0
  | single (X : α) {𝒰 : Finset α} {k : ℕ} : X ∈ 𝒲 → Clr (𝒰.erase X) k → Clr 𝒰 (k + 1)
  | pair (A B : α) {𝒰 : Finset α} {k : ℕ} : A ∈ 𝒲 → B ∈ 𝒲 →
      Clr (𝒰 \ pathSet P 𝒲 A B) k → Clr 𝒰 (k + 2)

variable {P 𝒲}

/-- A subfamily can be cleared at no greater cost. -/
theorem Clr.mono {𝒰 : Finset α} {k : ℕ} (h : Clr P 𝒲 𝒰 k) {𝒰₁ : Finset α} (hsub : 𝒰₁ ⊆ 𝒰) :
    ∃ k' ≤ k, Clr P 𝒲 𝒰₁ k' := by
  induction h generalizing 𝒰₁ with
  | nil =>
    have : 𝒰₁ = ∅ := Finset.subset_empty.mp hsub
    subst this
    exact ⟨0, le_rfl, Clr.nil⟩
  | single X hX _ ih =>
    obtain ⟨k', hk', h'⟩ := ih (Finset.erase_subset_erase X hsub)
    exact ⟨k' + 1, by omega, Clr.single X hX h'⟩
  | pair A B hA hB _ ih =>
    obtain ⟨k', hk', h'⟩ := ih (Finset.sdiff_subset_sdiff hsub le_rfl)
    exact ⟨k' + 2, by omega, Clr.pair A B hA hB h'⟩

omit [DecidableEq α] in
theorem leaves_empty : leaves P (∅ : Finset α) = ∅ := by
  unfold leaves; simp

theorem tau_empty : tau P (∅ : Finset α) = 0 := by
  have hF : ¬ IsFort P (∅ : Finset α) := by
    rintro ⟨hodd, -⟩
    rw [leaves_empty] at hodd
    exact (Nat.not_odd_zero hodd)
  rw [not_fort_tau hF, leaves_empty]; rfl

/-- **Lower bound.** Clearing `𝒰` costs at least `tau`.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Theorem 3)][bergeron2004], which gives the least cost through the leaves and short branches of
the tree of unoriented components. The form with `tau`, the leaves plus one for a fortress of
superhurdles, and its proof from the separation relation are derived here. -/
theorem tau_le_of_clr (hW : NCFam P 𝒲) {𝒰 : Finset α} {k : ℕ} (h : Clr P 𝒲 𝒰 k) (h𝒰 : 𝒰 ⊆ 𝒲) :
    tau P 𝒰 ≤ k := by
  induction h with
  | nil => rw [tau_empty]
  | @single X 𝒰 k hX _ ih =>
    have := tau_le_erase (P := P) 𝒰 X
    have := ih (fun x hx => h𝒰 (Finset.mem_of_mem_erase hx))
    omega
  | @pair A B 𝒰 k hA hB _ ih =>
    have := tau_le_diff (P := P) (𝒰 := 𝒰) (S := pathSet P 𝒲 A B)
      fun _ hX _ hY _ hZ => path_triple hW hA hB hX hY hZ
    have := ih (Finset.sdiff_subset.trans h𝒰)
    omega

end Clear

section Upper

variable [DecidableEq α] (hW : NCFam P 𝒲) {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲)

omit hW [DecidableEq α] in
/-- A leaf on the path between two members is one of them. -/
theorem leaf_mem_path {A B K : α} (hA : A ∈ 𝒰) (hB : B ∈ 𝒰) (hK : IsLeaf P 𝒰 K)
    (h : K ∈ pathSet P 𝒲 A B) : K = A ∨ K = B := by
  rcases (mem_pathSet.mp h).2 with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd ⟨A, hA, B, hB, Ne.symm e.1, Ne.symm e.2.1, e⟩ hK.2

include hW h𝒰

/-- For leaves `A` and `B` of `𝒰`, a subfamily of a noncrossing family `𝒲`, a member `K` of `𝒰` off
the path between `A` and `B` that is not a leaf separates from `A` a leaf off that path. -/
private theorem exists_leaf_off_path {A B K : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B)
    (hK : K ∈ 𝒰 \ pathSet P 𝒲 A B) (hnl : ¬ IsLeaf P 𝒰 K) :
    ∃ D ∈ 𝒰 \ pathSet P 𝒲 A B, IsLeaf P 𝒰 D ∧ Sep P K D A := by
  obtain ⟨hK𝒰, hKp⟩ := Finset.mem_sdiff.mp hK
  obtain ⟨D, hD, hKD⟩ := exists_leaf_below hW h𝒰 hA.1 hK𝒰 (fun e => hnl (e ▸ hA)) hnl
  refine ⟨D, Finset.mem_sdiff.mpr ⟨hD.1, fun hDp => ?_⟩, hD, hKD⟩
  rcases leaf_mem_path hA.1 hB.1 hD hDp with rfl | rfl
  · exact sep_ne hW (h𝒰 hK𝒰) (h𝒰 hD.1) hKD rfl
  · exact hKp (mem_pathSet.mpr ⟨h𝒰 hK𝒰, Or.inr (Or.inr (sep_symm hKD))⟩)

/-- A new leaf after deleting the path between two leaves separates every other remaining block from
the root. -/
theorem new_leaf_desc {A B V : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B)
    (hV : V ∈ leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰) :
    ∀ W ∈ 𝒰 \ pathSet P 𝒲 A B, W ≠ V → Sep P V W A := by
  rw [Finset.mem_sdiff, mem_leaves, mem_leaves] at hV
  obtain ⟨hVl', hVnl⟩ := hV
  obtain ⟨D, hD𝒰', hD, hVD⟩ := exists_leaf_off_path hW h𝒰 hA hB hVl'.1 hVnl
  intro W hW𝒰' hWV
  by_contra hns
  have h2 : ¬ Sep P V D W := fun h =>
    hVl'.2 ⟨D, hD𝒰', W, hW𝒰', fun e => hVnl (e ▸ hD), hWV, h⟩
  exact not_sep_trans hW (h𝒰 (Finset.mem_sdiff.mp hVl'.1).1) (h𝒰 hD.1)
    (h𝒰 (Finset.mem_sdiff.mp hW𝒰').1) (h𝒰 hA.1) hVD.1 hWV.symm hVD.2.1 h2 hns hVD

/-- When `V` is a new leaf of `𝒰`, a subfamily of a noncrossing family `𝒲`, after deleting the path
between its leaves `A` and `B`, `V` separates a leaf `D` of `𝒰` other than `A` from `A` exactly when
`D` is not `B`. -/
private theorem new_leaf_sep_iff {A B V D : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B)
    (hV : V ∈ leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰) (hD : IsLeaf P 𝒰 D) (hDA : D ≠ A) :
    Sep P V D A ↔ D ≠ B := by
  have hV' := Finset.mem_sdiff.mp hV
  constructor
  · rintro h rfl
    obtain ⟨hV𝒰, hVp⟩ := Finset.mem_sdiff.mp (mem_leaves.mp hV'.1).1
    exact hVp (mem_pathSet.mpr ⟨h𝒰 hV𝒰, Or.inr (Or.inr (sep_symm h))⟩)
  · exact fun hDB => new_leaf_desc hW h𝒰 hA hB hV D
      (Finset.mem_sdiff.mpr ⟨hD.1, fun h => (leaf_mem_path hA.1 hB.1 hD h).elim hDA hDB⟩)
      fun e => hV'.2 (e ▸ mem_leaves.mpr hD)

/-- At most one new leaf appears when the path between two leaves is deleted. -/
theorem card_new_leaves_le {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) :
    (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have ha' := Finset.mem_sdiff.mp ha
  have hb' := Finset.mem_sdiff.mp hb
  have hb𝒰' : b ∈ 𝒰 \ pathSet P 𝒲 A B := (mem_leaves.mp hb'.1).1
  have ha𝒰' : a ∈ 𝒰 \ pathSet P 𝒲 A B := (mem_leaves.mp ha'.1).1
  have s1 := new_leaf_desc hW h𝒰 hA hB ha b hb𝒰' (Ne.symm hne)
  have s2 := new_leaf_desc hW h𝒰 hA hB hb a ha𝒰' hne
  exact sep_asymm hW (h𝒰 (Finset.mem_sdiff.mp ha𝒰').1) (h𝒰 (Finset.mem_sdiff.mp hb𝒰').1)
    (h𝒰 hA.1) s1 s2

omit hW h𝒰 in
/-- The leaves of `𝒰` outside the path are leaves of `𝒰` minus the path. -/
theorem leaves_inter_leaves {A B : α} :
    leaves P (𝒰 \ pathSet P 𝒲 A B) ∩ leaves P 𝒰 = leaves P 𝒰 \ pathSet P 𝒲 A B := by
  refine Finset.Subset.antisymm (fun x hx => ?_)
    (Finset.subset_inter leaves_sdiff_subset Finset.sdiff_subset)
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_sdiff.mpr ⟨h2, (Finset.mem_sdiff.mp (mem_leaves.mp h1).1).2⟩

omit hW in
/-- The leaves of `𝒰` on the path between two leaves are those two. -/
theorem leaves_inter_path {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B) :
    leaves P 𝒰 ∩ pathSet P 𝒲 A B = {A, B} := by
  ext x
  simp only [Finset.mem_inter, mem_leaves, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact leaf_mem_path hA.1 hB.1 h1 h2
  · rintro (rfl | rfl)
    · exact ⟨hA, mem_pathSet.mpr ⟨h𝒰 hA.1, Or.inl rfl⟩⟩
    · exact ⟨hB, mem_pathSet.mpr ⟨h𝒰 hB.1, Or.inr (Or.inl rfl)⟩⟩

omit hW in
/-- **Counting the leaves after deleting a path between two leaves.** -/
theorem card_leaves_pair {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B) :
    (leaves P (𝒰 \ pathSet P 𝒲 A B)).card + 2 =
      (leaves P 𝒰).card + (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card := by
  have h1 := Finset.card_sdiff_add_card_inter (leaves P (𝒰 \ pathSet P 𝒲 A B)) (leaves P 𝒰)
  have h2 := Finset.card_sdiff_add_card_inter (leaves P 𝒰) (pathSet P 𝒲 A B)
  rw [leaves_inter_leaves] at h1
  rw [leaves_inter_path h𝒰 hA hB hAB, Finset.card_pair hAB] at h2
  omega

/-- With two leaves only, the path between them contains everything. -/
theorem diff_path_empty {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B)
    (hcard : (leaves P 𝒰).card = 2) : 𝒰 \ pathSet P 𝒲 A B = ∅ := by
  have hsub : leaves P 𝒰 ⊆ pathSet P 𝒲 A B := by
    refine Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left ?_)
    rw [leaves_inter_path h𝒰 hA hB hAB, Finset.card_pair hAB, hcard]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun K hK => ?_
  obtain ⟨D, hDp, hD, -⟩ := exists_leaf_off_path hW h𝒰 hA hB hK
    fun hl => (Finset.mem_sdiff.mp hK).2 (hsub (mem_leaves.mpr hl))
  exact (Finset.mem_sdiff.mp hDp).2 (hsub (mem_leaves.mpr hD))

/-- **Good pairs.** With at least four leaves, there are two leaves such that deleting the path
between them creates no new leaf. -/
theorem exists_good_pair (h4 : 4 ≤ (leaves P 𝒰).card) :
    ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B ∧
      leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅ := by
  have hne : (leaves P 𝒰).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hAΛ⟩ := hne
  have h3 : 2 < ((leaves P 𝒰).erase A).card := by
    rw [Finset.card_erase_of_mem hAΛ]; omega
  obtain ⟨B, D1, D2, hB, hD1, hD2, hBD1, hBD2, hD1D2⟩ := Finset.two_lt_card_iff.mp h3
  rw [Finset.mem_erase, mem_leaves] at hB hD1 hD2
  have hA := mem_leaves.mp hAΛ
  by_cases hN : leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅
  · exact ⟨A, B, hA, hB.2, Ne.symm hB.1, hN⟩
  -- a new leaf `V` appears after deleting the path between `A` and `B`
  obtain ⟨V, hV⟩ := Finset.nonempty_iff_ne_empty.mpr hN
  refine ⟨A, D1, hA, hD1.2, Ne.symm hD1.1, Finset.eq_empty_iff_forall_notMem.mpr fun V' hV' => ?_⟩
  -- and a new leaf `V'` after deleting the path between `A` and `D1`
  have hV𝒲 := h𝒰 (Finset.mem_sdiff.mp (mem_leaves.mp (Finset.mem_sdiff.mp hV).1).1).1
  have hV'𝒲 := h𝒰 (Finset.mem_sdiff.mp (mem_leaves.mp (Finset.mem_sdiff.mp hV').1).1).1
  have sV {D : α} := new_leaf_sep_iff (D := D) hW h𝒰 hA hB.2 hV
  have sV' {D : α} := new_leaf_sep_iff (D := D) hW h𝒰 hA hD1.2 hV'
  have hVD1 := (sV hD1.2 hD1.1).mpr hBD1.symm
  have hV'D1 : ¬ Sep P V' D1 A := fun h => (sV' hD1.2 hD1.1).mp h rfl
  rcases sep_chain hW hV𝒲 hV'𝒲 (h𝒰 hD2.2.1) (h𝒰 hA.1) ((sV hD2.2 hD2.1).mpr hBD2.symm)
    ((sV' hD2.2 hD2.1).mpr hD1D2.symm) with rfl | e | e
  · exact hV'D1 hVD1
  · exact (sV hB.2 hB.1).mp (sep_trans hW hV𝒲 hV'𝒲 (h𝒰 hB.2.1) (h𝒰 hA.1) e
      ((sV' hB.2 hB.1).mpr hBD1)) rfl
  · exact hV'D1 (sep_trans hW hV'𝒲 hV𝒲 (h𝒰 hD1.2.1) (h𝒰 hA.1) e hVD1)

omit hW h𝒰 in
/-- Deleting a leaf that is not a superhurdle creates no new leaf. -/
theorem leaves_erase_of_not_super {X : α} (hX : IsLeaf P 𝒰 X) (hns : ¬ IsSuper P 𝒰 X) :
    leaves P (𝒰.erase X) = (leaves P 𝒰).erase X := by
  refine Finset.Subset.antisymm (fun V hV => ?_) leaves_erase_subset
  rw [mem_leaves] at hV
  obtain ⟨hVX, hV𝒰⟩ := Finset.mem_erase.mp hV.1
  exact Finset.mem_erase.mpr
    ⟨hVX, mem_leaves.mpr (by_contra fun hnl => hns ⟨hX, V, hV𝒰, hnl, hV⟩)⟩

omit hW h𝒰 in
theorem one_le_tau_of_card_one {U : α} (h : 𝒰 = {U}) : 1 ≤ tau P 𝒰 := by
  subst h
  exact (Finset.card_pos.mpr ⟨U, mem_leaves.mpr ⟨Finset.mem_singleton_self U,
    fun ⟨_, hV, _, _, hVU, _⟩ => hVU (Finset.mem_singleton.mp hV)⟩⟩).trans_le (tau_ge_card _)

omit hW h𝒰 in
/-- A family with an even number of leaves is no fortress, so its `tau` is that number. -/
private theorem tau_eq_of_even (h : (leaves P 𝒰).card % 2 = 0) :
    tau P 𝒰 = (leaves P 𝒰).card :=
  not_fort_tau fun hF => Nat.not_odd_iff.mpr h hF.1

/-- **Existence of a good move.** A nonempty family has a move that lowers `tau` by its cost. -/
theorem exists_move (hne : 𝒰.Nonempty) :
    (∃ X ∈ 𝒰, tau P (𝒰.erase X) + 1 ≤ tau P 𝒰) ∨
      (∃ A ∈ 𝒰, ∃ B ∈ 𝒰, A ≠ B ∧ tau P (𝒰 \ pathSet P 𝒲 A B) + 2 ≤ tau P 𝒰) := by
  rcases hne.exists_eq_singleton_or_nontrivial with ⟨U, rfl⟩ | hnt
  · refine Or.inl ⟨U, Finset.mem_singleton_self U, ?_⟩
    rw [Finset.erase_singleton, tau_empty]
    exact one_le_tau_of_card_one rfl
  obtain ⟨A, B, hA, hB, hAB⟩ := two_leaves hW h𝒰 hnt.two_le_card
  have hh : 1 < (leaves P 𝒰).card :=
    Finset.one_lt_card_iff.mpr ⟨A, B, mem_leaves.mpr hA, mem_leaves.mpr hB, hAB⟩
  by_cases hF : IsFort P 𝒰
  · refine Or.inr ⟨A, hA.1, B, hB.1, hAB, ?_⟩
    have hpair := card_leaves_pair h𝒰 hA hB hAB
    have hNle := card_new_leaves_le hW h𝒰 hA hB
    have hodd := Nat.odd_iff.mp hF.1
    rw [fort_tau hF]
    by_cases hN : leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅
    · rw [hN, Finset.card_empty] at hpair
      rw [fort_tau (fort_sdiff hF
        (fun _ hX _ hY _ hZ => path_triple hW (h𝒰 hA.1) (h𝒰 hB.1) hX hY hZ)
        (by rw [leaves_inter_path h𝒰 hA hB hAB, Finset.card_pair hAB])
        ((Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hN)).symm.trans
          leaves_inter_leaves))]
      omega
    · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN)
      rw [tau_eq_of_even (by omega)]
      omega
  rw [not_fort_tau hF]
  by_cases hodd : Odd (leaves P 𝒰).card
  · obtain ⟨X, hX, hXs⟩ : ∃ X, IsLeaf P 𝒰 X ∧ ¬ IsSuper P 𝒰 X := by
      by_contra hc
      push Not at hc
      exact hF ⟨hodd, hc⟩
    have hcard := Finset.card_erase_add_one (mem_leaves.mpr hX)
    rw [← leaves_erase_of_not_super hX hXs] at hcard
    rw [Nat.odd_iff] at hodd
    exact Or.inl ⟨X, hX.1, by rw [tau_eq_of_even (by omega)]; omega⟩
  · rw [Nat.not_odd_iff] at hodd
    -- an even number of leaves: find two leaves whose path creates no new leaf
    obtain ⟨A', B', hA', hB', hAB', hN⟩ : ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B ∧
        leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅ := by
      by_cases h4 : 4 ≤ (leaves P 𝒰).card
      · exact exists_good_pair hW h𝒰 h4
      · refine ⟨A, B, hA, hB, hAB, ?_⟩
        rw [diff_path_empty hW h𝒰 hA hB hAB (by omega), leaves_empty, Finset.empty_sdiff]
    have hpair := card_leaves_pair h𝒰 hA' hB' hAB'
    rw [hN, Finset.card_empty] at hpair
    exact Or.inr ⟨A', hA'.1, B', hB'.1, hAB', by rw [tau_eq_of_even (by omega)]; omega⟩

end Upper

section Final

variable [DecidableEq α] (hW : NCFam P 𝒲)
include hW

/-- Every subfamily of `𝒲` of at most `n` blocks can be cleared at cost `tau`. -/
theorem exists_clr_aux : ∀ (n : ℕ) (𝒰 : Finset α), 𝒰.card = n → 𝒰 ⊆ 𝒲 →
    ∃ k, Clr P 𝒲 𝒰 k ∧ k ≤ tau P 𝒰 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro 𝒰 hc h𝒰
    rcases 𝒰.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Clr.nil, by rw [tau_empty]⟩
    rcases exists_move hW h𝒰 hne with ⟨X, hX, hlt⟩ | ⟨A, hA, B, hB, -, hlt⟩
    · obtain ⟨k, hk, hkt⟩ := ih _ (hc ▸ Finset.card_erase_lt_of_mem hX) (𝒰.erase X) rfl
        ((Finset.erase_subset X 𝒰).trans h𝒰)
      exact ⟨k + 1, Clr.single X (h𝒰 hX) hk, by omega⟩
    · have hcard : (𝒰 \ pathSet P 𝒲 A B).card < n :=
        hc ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨A, hA,
          fun h => (Finset.mem_sdiff.mp h).2 (mem_pathSet.mpr ⟨h𝒰 hA, Or.inl rfl⟩)⟩)
      obtain ⟨k, hk, hkt⟩ := ih _ hcard _ rfl (Finset.sdiff_subset.trans h𝒰)
      exact ⟨k + 2, Clr.pair A B (h𝒰 hA) (h𝒰 hB) hk, by omega⟩

/-- **Upper bound.** Every subfamily of `𝒲` can be cleared at cost `tau`.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Theorem 3)][bergeron2004], which gives the least cost through the leaves and short branches of
the tree of unoriented components. The form with `tau`, the leaves plus one for a fortress of
superhurdles, and its proof from the separation relation are derived here. -/
theorem exists_clr {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) : ∃ k, Clr P 𝒲 𝒰 k ∧ k ≤ tau P 𝒰 :=
  exists_clr_aux hW _ 𝒰 rfl h𝒰

/-- `tau` is monotone: it is the least clearing cost. -/
theorem tau_mono {𝒰 𝒰₁ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h1 : 𝒰₁ ⊆ 𝒰) : tau P 𝒰₁ ≤ tau P 𝒰 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h𝒰
  obtain ⟨k', hk', hc⟩ := hk.mono h1
  have := tau_le_of_clr hW hc (h1.trans h𝒰)
  omega

/-- Clearing a family from a subfamily by erasing one more block. -/
theorem tau_le_of_erase {𝒰 𝒰₀ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h0 : 𝒰₀ ⊆ 𝒲) {X : α} (hX : X ∈ 𝒲)
    (h : 𝒰.erase X ⊆ 𝒰₀) : tau P 𝒰 ≤ tau P 𝒰₀ + 1 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h0
  obtain ⟨k', hk', hc⟩ := hk.mono h
  have := tau_le_of_clr hW (Clr.single X hX hc) h𝒰
  omega

/-- Clearing a family from a subfamily by deleting the path between two blocks. -/
theorem tau_le_of_pair {𝒰 𝒰₀ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h0 : 𝒰₀ ⊆ 𝒲) {A B : α} (hA : A ∈ 𝒲)
    (hB : B ∈ 𝒲) (h : 𝒰 \ pathSet P 𝒲 A B ⊆ 𝒰₀) : tau P 𝒰 ≤ tau P 𝒰₀ + 2 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h0
  obtain ⟨k', hk', hc⟩ := hk.mono h
  have := tau_le_of_clr hW (Clr.pair A B hA hB hc) h𝒰
  omega

end Final

section Congr

variable {P' : α → Finset ℕ} {𝒰 : Finset α}
  (h : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ W ∈ 𝒰, Sep P U V W ↔ Sep P' U V W)

include h

theorem isLeaf_congr {𝒱 : Finset α} (hsub : 𝒱 ⊆ 𝒰) (U : α) :
    IsLeaf P 𝒱 U ↔ IsLeaf P' 𝒱 U := by
  refine and_congr_right fun hU => not_congr (exists_congr fun V => and_congr_right fun hV =>
    exists_congr fun W => and_congr_right fun hW => ?_)
  rw [h U (hsub hU) V (hsub hV) W (hsub hW)]

variable [DecidableEq α] in
theorem isSuper_congr (U : α) : IsSuper P 𝒰 U ↔ IsSuper P' 𝒰 U := by
  unfold IsSuper
  have hs : 𝒰.erase U ⊆ 𝒰 := Finset.erase_subset _ _
  simp only [isLeaf_congr h (le_refl 𝒰), isLeaf_congr h hs]

theorem leaves_congr : leaves P 𝒰 = leaves P' 𝒰 := by
  ext U
  rw [mem_leaves, mem_leaves, isLeaf_congr h (le_refl 𝒰)]

variable [DecidableEq α] in
/-- `tau` depends only on the separation relation among the members. -/
theorem tau_congr : tau P 𝒰 = tau P' 𝒰 := by
  classical
  unfold tau IsFort
  simp only [leaves_congr h, isLeaf_congr h (le_refl 𝒰), isSuper_congr h]
  congr

end Congr

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
