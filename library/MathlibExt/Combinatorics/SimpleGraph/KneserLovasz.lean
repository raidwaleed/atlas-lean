/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Kneser–Lovász theorem

For `0 < k` and `2 * k ≤ n`, the Kneser graph on the `k`-subsets of an
`n`-element set has chromatic number `n - 2 * k + 2`.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted

open Finset

abbrev KneserVertex (n k : ℕ) := { s : Finset (Fin n) // s.card = k }

def kneserGraph (n k : ℕ) : SimpleGraph (KneserVertex n k) where
  Adj x y := Disjoint x.val y.val ∧ x ≠ y
  symm.symm := by
    intro a b ⟨hdisj, hne⟩
    exact ⟨hdisj.symm, hne.symm⟩
  loopless.irrefl := by
    intro a ⟨_, hne⟩
    exact hne rfl

instance (n k : ℕ) : DecidableRel (kneserGraph n k).Adj := by
  unfold kneserGraph
  infer_instance

/-- **Adjacency in the Kneser graph.** For natural numbers $n$ and $k$ and $k$-element subsets
$x$ and $y$ of $\{0, 1, \dots, n-1\}$, the vertices $x$ and $y$ of the Kneser graph $K(n, k)$
are adjacent if and only if $x$ and $y$ are disjoint and $x \ne y$. -/
public theorem kneserGraph_adj_iff (n k : ℕ) (x y : KneserVertex n k) :
    (kneserGraph n k).Adj x y ↔ Disjoint x.val y.val ∧ x ≠ y :=
  Iff.rfl

private def knNegLabel {n : ℕ} (l : Bool × Fin n) : Bool × Fin n := (!l.1, l.2)

private theorem knNegLabel_invol {n : ℕ} : Function.Involutive (@knNegLabel n) := by
  classical
  intro l
  obtain ⟨b, i⟩ := l
  cases b <;> rfl

private theorem knNegLabel_inj {n : ℕ} : Function.Injective (@knNegLabel n) :=
  knNegLabel_invol.injective

private theorem knNegLabel_invol_apply {n : ℕ} (l : Bool × Fin n) :
    knNegLabel (knNegLabel l) = l :=
  knNegLabel_invol l

private def knNegLabelEmb {n : ℕ} : (Bool × Fin n) ↪ (Bool × Fin n) :=
  ⟨knNegLabel, knNegLabel_inj⟩

private def knNegCell {n : ℕ} (x : Finset (Bool × Fin n)) : Finset (Bool × Fin n) :=
  x.map knNegLabelEmb

private theorem knNegCell_empty {n : ℕ} :
    knNegCell (∅ : Finset (Bool × Fin n)) = ∅ := by
  classical
  simp [knNegCell]

private theorem knNegCell_card {n : ℕ} (x : Finset (Bool × Fin n)) :
    (knNegCell x).card = x.card := by
  classical
  simp [knNegCell]

private theorem knMem_negCell {n : ℕ} {x : Finset (Bool × Fin n)} {l : Bool × Fin n} :
    l ∈ knNegCell x ↔ ∃ m ∈ x, knNegLabel m = l := by
  classical
  rw [knNegCell]
  exact Finset.mem_map

private theorem knNegLabel_mem_negCell {n : ℕ} {x : Finset (Bool × Fin n)}
    {m : Bool × Fin n} (hm : m ∈ x) : knNegLabel m ∈ knNegCell x := by
  classical
  rw [knMem_negCell]
  exact ⟨m, hm, rfl⟩

private theorem knNegCell_invol {n : ℕ} (x : Finset (Bool × Fin n)) :
    knNegCell (knNegCell x) = x := by
  classical
  ext l
  simp only [knMem_negCell]
  constructor
  · rintro ⟨m, hm, hml⟩
    obtain ⟨m', hm', hm'm⟩ := hm
    have hme : m' = l := by
      have h1 : knNegLabel (knNegLabel m') = knNegLabel m :=
        congrArg knNegLabel hm'm
      rwa [knNegLabel_invol_apply, hml] at h1
    rw [← hme]
    exact hm'
  · intro hl
    exact ⟨knNegLabel l, ⟨l, hl, rfl⟩, knNegLabel_invol_apply l⟩

private def knConsistent {n : ℕ} (x : Finset (Bool × Fin n)) : Prop :=
  ∀ l ∈ x, knNegLabel l ∉ x

private def knIsChain {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) : Prop :=
  ∀ a ∈ σ, ∀ b ∈ σ, a ⊆ b ∨ b ⊆ a

private def knChain {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) : Prop :=
  σ.Nonempty ∧ (∀ x ∈ σ, knConsistent x) ∧ knIsChain σ

private def knTop {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) :
    Finset (Bool × Fin n) :=
  σ.sup id

private def knImg {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Finset (Bool × Fin n) :=
  σ.image L

private def knHappy {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Prop :=
  knChain σ ∧ knTop σ ⊆ knImg σ L

private def knTight {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Prop :=
  knHappy σ L ∧ σ.card = (knTop σ).card

private def knLoose {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Prop :=
  knHappy σ L ∧ σ.card = (knTop σ).card + 1

private def knAntipodal {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n) : Prop :=
  ∀ x, knConsistent x → x.Nonempty → L (knNegCell x) = knNegLabel (L x)

private def knNoCompl {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n) : Prop :=
  ∀ x y, knConsistent x → knConsistent y → x ⊆ y → L y ≠ knNegLabel (L x)

private theorem knMem_subset_top {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {x : Finset (Bool × Fin n)} (hx : x ∈ σ) : x ⊆ knTop σ := by
  classical
  have h := Finset.le_sup (s := σ) (f := id) hx
  simpa [knTop] using h

private theorem knTop_sup_le {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {m : Finset (Bool × Fin n)} (h : ∀ x ∈ σ, x ⊆ m) : knTop σ ⊆ m := by
  classical
  have h2 : σ.sup id ≤ m := by
    rw [Finset.sup_le_iff]
    intro b hb
    simpa using h b hb
  simpa [knTop] using h2

private theorem knChain_top_mem {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : knTop σ ∈ σ := by
  classical
  obtain ⟨hne, _, hchain⟩ := h
  obtain ⟨m, hmσ, hmax⟩ := Finset.exists_max_image σ Finset.card hne
  have hsub : ∀ x ∈ σ, x ⊆ m := by
    intro x hx
    rcases hchain x hx m hmσ with hsub | hsub
    · exact hsub
    · have hle : x.card ≤ m.card := hmax x hx
      have hme : m = x := Finset.eq_of_subset_of_card_le hsub hle
      subst hme
      exact Subset.rfl
  have htop : knTop σ = m := by
    apply le_antisymm
    · exact knTop_sup_le σ hsub
    · exact knMem_subset_top σ hmσ
  rw [htop]
  exact hmσ

private theorem knChain_eq_of_mem_card_eq {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (hchain : knIsChain σ) {a b : Finset (Bool × Fin n)}
    (ha : a ∈ σ) (hb : b ∈ σ) (hcard : a.card = b.card) : a = b := by
  classical
  rcases hchain a ha b hb with h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm

private theorem knChain_card_le {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : σ.card ≤ (knTop σ).card + 1 := by
  classical
  obtain ⟨_, _, hchain⟩ := h
  have hmaps : Set.MapsTo Finset.card (↑σ : Set (Finset (Bool × Fin n)))
      (↑(Finset.range ((knTop σ).card + 1)) : Set ℕ) := by
    intro x hx
    have hxσ : x ∈ σ := Finset.mem_coe.mp hx
    have hsub : x ⊆ knTop σ := knMem_subset_top σ hxσ
    have hcc := Finset.card_le_card hsub
    rw [Finset.mem_coe, Finset.mem_range]
    omega
  have hinj : Set.InjOn Finset.card (↑σ : Set (Finset (Bool × Fin n))) := by
    intro a ha b hb hab
    have ha' : a ∈ σ := Finset.mem_coe.mp ha
    have hb' : b ∈ σ := Finset.mem_coe.mp hb
    exact knChain_eq_of_mem_card_eq σ hchain ha' hb' hab
  have hle := Finset.card_le_card_of_injOn Finset.card hmaps hinj
  rwa [Finset.card_range] at hle

private theorem knChain_insert {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {v : Finset (Bool × Fin n)} (hchain : knChain σ) (hcons : knConsistent v)
    (hcomp : ∀ x ∈ σ, x ⊆ v ∨ v ⊆ x) : knChain (insert v σ) := by
  classical
  obtain ⟨_, hconsσ, hch⟩ := hchain
  refine ⟨Finset.insert_nonempty v σ, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hcons
    · exact hconsσ x hx
  · intro a ha b hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl Subset.rfl
    · exact (hcomp b hb).symm
    · exact hcomp a ha
    · exact hch a ha b hb

private theorem knTop_insert {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (v : Finset (Bool × Fin n)) : knTop (insert v σ) = v ∪ knTop σ := by
  classical
  have h : (insert v σ).sup id = id v ⊔ σ.sup id := Finset.sup_insert
  have h2 : id v ⊔ σ.sup id = v ∪ knTop σ := by
    simp [knTop, Finset.sup_eq_union]
  unfold knTop
  rw [h]
  exact h2

private theorem knTop_insert_of_subset {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (v : Finset (Bool × Fin n)) (h : v ⊆ knTop σ) :
    knTop (insert v σ) = knTop σ := by
  classical
  rw [knTop_insert]
  exact Finset.union_eq_right.mpr h

private theorem knTop_insert_of_supset {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (v : Finset (Bool × Fin n)) (h : knTop σ ⊆ v) :
    knTop (insert v σ) = v := by
  classical
  rw [knTop_insert]
  exact Finset.union_eq_left.mpr h

private theorem knImageCard_subset {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) :
    σ.image Finset.card ⊆ Finset.range ((knTop σ).card + 1) := by
  classical
  intro j hj
  rw [Finset.mem_image] at hj
  obtain ⟨x, hx, rfl⟩ := hj
  rw [Finset.mem_range]
  have hle := Finset.card_le_card (knMem_subset_top σ hx)
  omega

private theorem knImageCard_card {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : (σ.image Finset.card).card = σ.card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha' : a ∈ σ := Finset.mem_coe.mp ha
  have hb' : b ∈ σ := Finset.mem_coe.mp hb
  exact knChain_eq_of_mem_card_eq σ h.2.2 ha' hb' hab

private theorem knHappy_card_eq {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knHappy σ L) :
    σ.card = (knTop σ).card ∨ σ.card = (knTop σ).card + 1 := by
  classical
  obtain ⟨hchain, hsub⟩ := h
  have h1 : (knTop σ).card ≤ (knImg σ L).card := Finset.card_le_card hsub
  have h2 : (knImg σ L).card ≤ σ.card := by
    unfold knImg
    exact Finset.card_image_le
  have h3 : σ.card ≤ (knTop σ).card + 1 := knChain_card_le σ hchain
  omega

private theorem knTight_image {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    knImg σ L = knTop σ := by
  classical
  obtain ⟨⟨_, hsub⟩, hcard⟩ := h
  have h2 : (knImg σ L).card ≤ (knTop σ).card := by
    calc (knImg σ L).card ≤ σ.card := by
            unfold knImg
            exact Finset.card_image_le
      _ = (knTop σ).card := hcard
  have heq := Finset.eq_of_subset_of_card_le hsub h2
  exact heq.symm

private theorem knTight_injOn {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    Set.InjOn L (↑σ : Set (Finset (Bool × Fin n))) := by
  classical
  have htop : knImg σ L = knTop σ := knTight_image σ L h
  obtain ⟨_, hcard⟩ := h
  have h2 : (σ.image L).card = σ.card := by
    have hcc := congrArg Finset.card htop
    simp only [knImg] at hcc
    omega
  exact Finset.injOn_of_card_image_eq h2

private theorem knTight_top_card_pos {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    1 ≤ (knTop σ).card := by
  classical
  obtain ⟨⟨⟨hne, _, _⟩, _⟩, hcard⟩ := h
  obtain ⟨x, hx⟩ := hne
  have h1 : 1 ≤ σ.card := Finset.one_le_card.mpr ⟨x, hx⟩
  omega

private theorem knLoose_imageCard {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L) :
    σ.image Finset.card = Finset.range ((knTop σ).card + 1) := by
  classical
  obtain ⟨⟨hchain, _⟩, hcard⟩ := h
  have hsub := knImageCard_subset σ
  have hcc := knImageCard_card σ hchain
  have hreq : (σ.image Finset.card).card = (Finset.range ((knTop σ).card + 1)).card := by
    rw [hcc, hcard, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private theorem knLoose_has_level {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L) {j : ℕ}
    (hj : j ≤ (knTop σ).card) : ∃ x ∈ σ, x.card = j := by
  classical
  have hmem : j ∈ σ.image Finset.card := by
    rw [knLoose_imageCard σ L h, Finset.mem_range]
    omega
  obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hmem
  exact ⟨x, hx, hxj⟩

private theorem knLoose_empty_mem {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L) : ∅ ∈ σ := by
  classical
  obtain ⟨x, hx, hxj⟩ := knLoose_has_level σ L h (Nat.zero_le _)
  have hx0 : x = ∅ := Finset.card_eq_zero.mp hxj
  rwa [hx0] at hx

private theorem knTight_missing {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    ∃ j, j ≤ (knTop σ).card ∧
      σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_eq_insert_iff.mpr ⟨knImageCard_subset σ, by
    rw [knImageCard_card σ h.1.1, h.2, Finset.card_range]⟩
  refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp ?_), ?_⟩
  · rw [← heq]
    exact Finset.mem_insert_self j _
  · rw [← heq, Finset.erase_insert hj]

private theorem knTight_no_level {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j)
    {x : Finset (Bool × Fin n)} (hx : x ∈ σ) : x.card ≠ j := by
  classical
  intro hcx
  have hmem : x.card ∈ (Finset.range ((knTop σ).card + 1)).erase j := by
    rw [← hj]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  exact (Finset.mem_erase.mp hmem).1 hcx

private theorem knTight_has_level {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j)
    {m : ℕ} (hm : m ≤ (knTop σ).card) (hmj : m ≠ j) : ∃ x ∈ σ, x.card = m := by
  classical
  have hmem : m ∈ σ.image Finset.card := by
    rw [hj, Finset.mem_erase, Finset.mem_range]
    exact ⟨hmj, by omega⟩
  obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hmem
  exact ⟨x, hx, hxj⟩

private theorem knTight_empty_iff {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j) :
    (∅ ∈ σ) ↔ j ≠ 0 := by
  classical
  constructor
  · intro hmem heq
    subst heq
    exact knTight_no_level σ hj hmem Finset.card_empty
  · intro hne
    obtain ⟨x, hx, hxj⟩ := knTight_has_level σ hj (Nat.zero_le _) (Ne.symm hne)
    have hx0 : x = ∅ := Finset.card_eq_zero.mp hxj
    rwa [hx0] at hx

private theorem knBetween_mem {α : Type*} [DecidableEq α] {a b : Finset α}
    (hab : a ⊆ b) {v : Finset α} :
    v ∈ (b \ a).image (fun x => insert x a) ↔
      a ⊆ v ∧ v ⊆ b ∧ v.card = a.card + 1 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxb, hxa⟩ := Finset.mem_sdiff.mp hx
    exact ⟨Finset.subset_insert x a, Finset.insert_subset hxb hab,
      Finset.card_insert_of_notMem hxa⟩
  · rintro ⟨hav, hvb, hcard⟩
    obtain ⟨x, hxa, rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hav, hcard.symm⟩
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hvb (Finset.mem_insert_self x a), hxa⟩, rfl⟩

private theorem knBetween_card {α : Type*} [DecidableEq α] {a b : Finset α}
    (hab : a ⊆ b) (hcard : b.card = a.card + 2) :
    ((b \ a).image (fun x => insert x a)).card = 2 := by
  rw [Finset.card_image_of_injOn ((Finset.insert_inj_on a).mono fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2), Finset.card_sdiff_of_subset hab]
  omega

open Classical in
private noncomputable def knOut {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Finset (Finset (Bool × Fin n)) :=
  Finset.univ.filter (fun v => v ∉ σ ∧ knChain (insert v σ) ∧ knTop (insert v σ) ⊆ knImg σ L)

open Classical in
private noncomputable def knIn {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) : Finset (Finset (Bool × Fin n)) :=
  σ.filter (fun w => knHappy (σ.erase w) L ∧ knTop σ ⊆ knImg (σ.erase w) L)

private theorem knMem_out {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} {v : Finset (Bool × Fin n)} :
    v ∈ knOut σ L ↔
      v ∉ σ ∧ knChain (insert v σ) ∧ knTop (insert v σ) ⊆ knImg σ L := by
  classical
  unfold knOut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem knMem_in {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} {w : Finset (Bool × Fin n)} :
    w ∈ knIn σ L ↔
      w ∈ σ ∧ knHappy (σ.erase w) L ∧ knTop σ ⊆ knImg (σ.erase w) L := by
  classical
  unfold knIn
  rw [Finset.mem_filter]

private def knGAdj {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n)
    (σ τ : Finset (Finset (Bool × Fin n))) : Prop :=
  knHappy σ L ∧ knHappy τ L ∧
    ((∃ v, v ∉ σ ∧ τ = insert v σ ∧ knTop τ ⊆ knImg σ L) ∨
     (∃ w, w ∉ τ ∧ σ = insert w τ ∧ knTop σ ⊆ knImg τ L))

private theorem knGAdj_symm {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n)
    (σ τ : Finset (Finset (Bool × Fin n))) (h : knGAdj L σ τ) : knGAdj L τ σ := by
  classical
  obtain ⟨hs, ht, hdoor⟩ := h
  exact ⟨ht, hs, hdoor.elim Or.inr Or.inl⟩

private theorem knGAdj_irrefl {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n)
    (σ : Finset (Finset (Bool × Fin n))) (h : knGAdj L σ σ) : False := by
  classical
  obtain ⟨_, _, hdoor⟩ := h
  rcases hdoor with ⟨v, hv, heq, _⟩ | ⟨w, hw, heq, _⟩
  · have hcc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hv] at hcc
    omega
  · have hcc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hw] at hcc
    omega

private def knG {n : ℕ} (L : Finset (Bool × Fin n) → Bool × Fin n) :
    SimpleGraph (Finset (Finset (Bool × Fin n))) where
  Adj := knGAdj L
  symm := ⟨fun σ τ h => knGAdj_symm L σ τ h⟩
  loopless := ⟨fun σ h => knGAdj_irrefl L σ h⟩

private noncomputable instance knGDec {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    DecidableRel (knG L).Adj :=
  Classical.decRel _

private theorem knOut_neighbor {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} (hσ : knHappy σ L)
    {v : Finset (Bool × Fin n)} (hv : v ∈ knOut σ L) :
    (knG L).Adj σ (insert v σ) := by
  classical
  rw [knMem_out] at hv
  obtain ⟨hvn, hchain, htop⟩ := hv
  refine ⟨hσ, ⟨hchain, ?_⟩, Or.inl ⟨v, hvn, rfl, htop⟩⟩
  exact htop.trans (Finset.image_subset_image (Finset.subset_insert v σ))

private theorem knIn_neighbor {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} (hσ : knHappy σ L)
    {w : Finset (Bool × Fin n)} (hw : w ∈ knIn σ L) :
    (knG L).Adj σ (σ.erase w) := by
  classical
  rw [knMem_in] at hw
  obtain ⟨hwm, hhappy, htop⟩ := hw
  refine ⟨hσ, hhappy, Or.inr ⟨w, Finset.notMem_erase w σ, ?_, htop⟩⟩
  exact (Finset.insert_erase hwm).symm

private theorem knNeighbor_out_or_in {n : ℕ} {σ τ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} (h : (knG L).Adj σ τ) :
    (∃ v ∈ knOut σ L, insert v σ = τ) ∨ (∃ w ∈ knIn σ L, σ.erase w = τ) := by
  classical
  obtain ⟨_, hτ, hdoor⟩ := h
  rcases hdoor with ⟨v, hvn, heq, htop⟩ | ⟨w, hwn, heq, htop⟩
  · left
    have hchain : knChain (insert v σ) := by
      rw [← heq]
      exact hτ.1
    have htop' : knTop (insert v σ) ⊆ knImg σ L := by
      rw [← heq]
      exact htop
    have hmem : v ∈ knOut σ L := by
      rw [knMem_out]
      exact ⟨hvn, hchain, htop'⟩
    exact ⟨v, hmem, heq.symm⟩
  · right
    have hwm : w ∈ σ := by
      rw [heq]
      exact Finset.mem_insert_self w τ
    have herase : σ.erase w = τ := by
      rw [heq]
      exact Finset.erase_insert hwn
    have hhappy : knHappy (σ.erase w) L := by
      rw [herase]
      exact hτ
    have htop' : knTop σ ⊆ knImg (σ.erase w) L := by
      rw [herase]
      exact htop
    have hmem : w ∈ knIn σ L := by
      rw [knMem_in]
      exact ⟨hwm, hhappy, htop'⟩
    exact ⟨w, hmem, herase⟩

private theorem knNeighborFinset_eq {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hσ : knHappy σ L) :
    (knG L).neighborFinset σ =
      (knOut σ L).image (fun v => insert v σ) ∪
        (knIn σ L).image (fun w => σ.erase w) := by
  classical
  ext τ
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
  constructor
  · intro hadj
    rcases knNeighbor_out_or_in hadj with ⟨v, hv, heqv⟩ | ⟨w, hw, heqw⟩
    · left
      exact Finset.mem_image.mpr ⟨v, hv, heqv⟩
    · right
      exact Finset.mem_image.mpr ⟨w, hw, heqw⟩
  · intro hmem
    rcases hmem with hmem | hmem
    · obtain ⟨v, hv, heqv⟩ := Finset.mem_image.mp hmem
      rw [← heqv]
      exact knOut_neighbor hσ hv
    · obtain ⟨w, hw, heqw⟩ := Finset.mem_image.mp hmem
      rw [← heqw]
      exact knIn_neighbor hσ hw

private theorem knOutIn_disjoint {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    Disjoint ((knOut σ L).image (fun v => insert v σ))
      ((knIn σ L).image (fun w => σ.erase w)) := by
  classical
  rw [Finset.disjoint_left]
  intro τ h1 h2
  obtain ⟨v, hv, heqv⟩ := Finset.mem_image.mp h1
  obtain ⟨w, hw, heqw⟩ := Finset.mem_image.mp h2
  rw [knMem_out] at hv
  rw [knMem_in] at hw
  have h1c : τ.card = σ.card + 1 := by
    rw [← heqv]
    exact Finset.card_insert_of_notMem hv.1
  have h2c : (σ.erase w).card = σ.card - 1 := Finset.card_erase_of_mem hw.1
  have heqw' : σ.erase w = τ := heqw
  rw [heqw'] at h2c
  omega

private theorem knOut_image_card {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    ((knOut σ L).image (fun v => insert v σ)).card = (knOut σ L).card :=
  Finset.card_image_of_injOn ((Finset.insert_inj_on σ).mono fun _ hx =>
    (knMem_out.mp (Finset.mem_coe.mp hx)).1)

private theorem knIn_image_card {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    ((knIn σ L).image (fun w => σ.erase w)).card = (knIn σ L).card := by
  classical
  apply Finset.card_image_of_injOn
  refine Set.InjOn.mono ?_ (Finset.erase_injOn σ)
  intro x hx
  have hxo : x ∈ knIn σ L := Finset.mem_coe.mp hx
  exact Finset.mem_coe.mpr (knMem_in.mp hxo).1

private theorem knDegree_eq {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hσ : knHappy σ L) :
    (knG L).degree σ = (knOut σ L).card + (knIn σ L).card := by
  classical
  have hne := knNeighborFinset_eq σ L hσ
  have hdisj := knOutIn_disjoint σ L
  have hcard := Finset.card_union_of_disjoint hdisj
  have ho := knOut_image_card σ L
  have hi := knIn_image_card σ L
  unfold SimpleGraph.degree
  rw [hne, hcard, ho, hi]

private theorem knDegree_nothappy {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hσ : ¬ knHappy σ L) :
    (knG L).degree σ = 0 := by
  classical
  have hempty : (knG L).neighborFinset σ = ∅ := by
    ext τ
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro hadj
    obtain ⟨hs, _, _⟩ := hadj
    exact hσ hs
  unfold SimpleGraph.degree
  rw [hempty, Finset.card_empty]

private theorem knTight_no_in {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    knIn σ L = ∅ := by
  classical
  ext w
  simp only [knMem_in, Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨hwm, _, htopsub⟩ := hw
  obtain ⟨hhappy, hcard⟩ := h
  obtain ⟨x, hx⟩ := hhappy.1.1
  have hpos : 1 ≤ σ.card := Finset.one_le_card.mpr ⟨x, hx⟩
  have h1 : (knTop σ).card ≤ (knImg (σ.erase w) L).card :=
    Finset.card_le_card htopsub
  have h2 : (knImg (σ.erase w) L).card ≤ (σ.erase w).card := by
    unfold knImg
    exact Finset.card_image_le
  have h3 : (σ.erase w).card = σ.card - 1 := Finset.card_erase_of_mem hwm
  omega

private theorem knTight_out_card_eq {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j)
    {v : Finset (Bool × Fin n)} (hv : v ∈ knOut σ L) : v.card = j := by
  classical
  have himg : knImg σ L = knTop σ := knTight_image σ L h
  rw [knMem_out] at hv
  obtain ⟨hvn, hchainI, htopI⟩ := hv
  have hsub : v ⊆ knTop σ := by
    have hunion : v ∪ knTop σ ⊆ knTop σ := by
      rw [← knTop_insert]
      rw [himg] at htopI
      exact htopI
    exact Finset.subset_union_left.trans hunion
  have hle : v.card ≤ (knTop σ).card := Finset.card_le_card hsub
  by_contra hne
  obtain ⟨x, hx, hxc⟩ := knTight_has_level σ hj hle hne
  obtain ⟨_, _, hisch⟩ := hchainI
  have hxv : x ∈ insert v σ := Finset.mem_insert_of_mem hx
  have hvv : v ∈ insert v σ := Finset.mem_insert_self v σ
  have heq : x = v := knChain_eq_of_mem_card_eq _ hisch hxv hvv hxc
  rw [heq] at hx
  exact hvn hx

private theorem knTight_out_mem {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L)
    {v : Finset (Bool × Fin n)} (hsub : v ⊆ knTop σ)
    (hcomp : ∀ x ∈ σ, x ⊆ v ∨ v ⊆ x) (hvn : v ∉ σ) : v ∈ knOut σ L := by
  classical
  obtain ⟨hhappy, _⟩ := h
  obtain ⟨hchain, hsub2⟩ := hhappy
  have htopmem : knTop σ ∈ σ := knChain_top_mem σ hchain
  have hconsσ : ∀ x ∈ σ, knConsistent x := hchain.2.1
  have hconTop : knConsistent (knTop σ) := hconsσ _ htopmem
  have hconv : knConsistent v := by
    intro l hl hnl
    exact hconTop l (hsub hl) (hsub hnl)
  have hchainI := knChain_insert σ hchain hconv hcomp
  rw [knMem_out]
  refine ⟨hvn, hchainI, ?_⟩
  rw [knTop_insert_of_subset σ v hsub]
  exact hsub2

private theorem knTight_out_zero {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j)
    (hj0 : j = 0) : knOut σ L = {∅} := by
  classical
  ext v
  rw [Finset.mem_singleton]
  constructor
  · intro hv
    have hcv := knTight_out_card_eq σ L h hj hv
    rw [hj0] at hcv
    exact Finset.card_eq_zero.mp hcv
  · intro hv
    rw [hv]
    refine knTight_out_mem σ L h (Finset.empty_subset _) ?_ ?_
    · intro x _
      exact Or.inr (Finset.empty_subset x)
    · intro hcon
      have hne := knTight_no_level σ hj hcon
      rw [hj0] at hne
      exact hne Finset.card_empty

private theorem knTight_out_two {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) {j : ℕ}
    (hj : σ.image Finset.card = (Finset.range ((knTop σ).card + 1)).erase j)
    (hjle : j ≤ (knTop σ).card) (hjge : 1 ≤ j) : (knOut σ L).card = 2 := by
  classical
  have hchain : knChain σ := h.1.1
  have hcard : σ.card = (knTop σ).card := h.2
  have hisch : knIsChain σ := hchain.2.2
  have htop_hit : (knTop σ).card ∈ σ.image Finset.card :=
    Finset.mem_image.mpr ⟨knTop σ, knChain_top_mem σ hchain, rfl⟩
  rw [hj] at htop_hit
  have hkj : (knTop σ).card ≠ j := (Finset.mem_erase.mp htop_hit).1
  have hjlt : j + 1 ≤ (knTop σ).card := by omega
  obtain ⟨a, ha_mem, ha_card⟩ :=
    knTight_has_level (m := j - 1) σ hj (by omega) (by omega)
  obtain ⟨b, hb_mem, hb_card⟩ :=
    knTight_has_level (m := j + 1) σ hj hjlt (by omega)
  have hab : a ⊆ b := by
    rcases hisch a ha_mem b hb_mem with hsub | hsub
    · exact hsub
    · exfalso
      have hle := Finset.card_le_card hsub
      omega
  have hOut_eq : knOut σ L = (b \ a).image (fun x => insert x a) := by
    ext v
    rw [knBetween_mem hab]
    constructor
    · intro hv
      have hvj := knTight_out_card_eq σ L h hj hv
      rw [knMem_out] at hv
      obtain ⟨_, hchainI, _⟩ := hv
      obtain ⟨_, _, hischI⟩ := hchainI
      have hav : a ⊆ v := by
        rcases hischI a (Finset.mem_insert_of_mem ha_mem) v
            (Finset.mem_insert_self v σ) with hsub | hsub
        · exact hsub
        · exfalso
          have hle := Finset.card_le_card hsub
          omega
      have hvb : v ⊆ b := by
        rcases hischI v (Finset.mem_insert_self v σ) b
            (Finset.mem_insert_of_mem hb_mem) with hsub | hsub
        · exact hsub
        · exfalso
          have hle := Finset.card_le_card hsub
          omega
      refine ⟨hav, hvb, ?_⟩
      omega
    · intro hv
      obtain ⟨hav, hvb, hvc⟩ := hv
      have hvj : v.card = j := by omega
      have hsub_top : v ⊆ knTop σ :=
        hvb.trans (knMem_subset_top σ hb_mem)
      have hcomp : ∀ x ∈ σ, x ⊆ v ∨ v ⊆ x := by
        intro x hx
        have hxj : x.card ≠ j := knTight_no_level σ hj hx
        have hxa := hisch x hx a ha_mem
        have hxb := hisch x hx b hb_mem
        by_cases hlt : x.card < v.card
        · left
          rcases hxa with hsub | hsub
          · exact hsub.trans hav
          · have hle1 := Finset.card_le_card hsub
            have heq : x.card = a.card := by omega
            have hxeq : x = a :=
              knChain_eq_of_mem_card_eq σ hisch hx ha_mem heq
            rw [hxeq]
            exact hav
        · right
          have hlt' : v.card < x.card := by omega
          rcases hxb with hsub | hsub
          · have hle2 := Finset.card_le_card hsub
            have heq : x.card = b.card := by omega
            have hxeq : x = b :=
              knChain_eq_of_mem_card_eq σ hisch hx hb_mem heq
            rw [hxeq]
            exact hvb
          · exact hvb.trans hsub
      have hvn : v ∉ σ := by
        intro hcon
        exact knTight_no_level σ hj hcon hvj
      exact knTight_out_mem σ L h hsub_top hcomp hvn
  rw [hOut_eq]
  exact knBetween_card hab (by omega)

private theorem knTight_degree {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knTight σ L) :
    ((knG L).degree σ = 1 ∧ ∅ ∉ σ) ∨ ((knG L).degree σ = 2 ∧ ∅ ∈ σ) := by
  classical
  obtain ⟨hhappy, hcard⟩ := h
  obtain ⟨j, hjle, hjeq⟩ := knTight_missing σ L ⟨hhappy, hcard⟩
  have hin : (knIn σ L).card = 0 := by
    rw [knTight_no_in σ L ⟨hhappy, hcard⟩, Finset.card_empty]
  have hdeg : (knG L).degree σ = (knOut σ L).card := by
    rw [knDegree_eq σ L hhappy, hin, add_zero]
  by_cases hj0 : j = 0
  · left
    have hout : knOut σ L = {∅} :=
      knTight_out_zero σ L ⟨hhappy, hcard⟩ hjeq hj0
    have hempty : ∅ ∉ σ := by
      have hiff := knTight_empty_iff σ hjeq
      intro hcon
      have hne := hiff.mp hcon
      rw [hj0] at hne
      exact hne rfl
    rw [hdeg, hout, Finset.card_singleton]
    exact ⟨rfl, hempty⟩
  · right
    have hjge : 1 ≤ j := by omega
    have hout : (knOut σ L).card = 2 :=
      knTight_out_two σ L ⟨hhappy, hcard⟩ hjeq hjle hjge
    have hempty : ∅ ∈ σ := by
      have hiff := knTight_empty_iff σ hjeq
      apply hiff.mpr
      omega
    rw [hdeg, hout]
    exact ⟨rfl, hempty⟩

private theorem knLooseRepeat_no_out {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (him : (knImg σ L).card = (knTop σ).card) : knOut σ L = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨hvn, hchainI, htopI⟩ := knMem_out.mp hv
  have hcard := knChain_card_le _ hchainI
  have hle := Finset.card_le_card htopI
  rw [Finset.card_insert_of_notMem hvn, h.2] at hcard
  omega

/-- If `σ` is a chain (`hσ`), `w` is a member of `σ` (`hw`), `σ.erase w` is nonempty (`hne`), and
every element of `knTop σ` is the `L`-label of a member of `σ.erase w` (`htop`), then
`w ∈ knIn σ L`. -/
private theorem knMem_in_of_subset {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} {w : Finset (Bool × Fin n)}
    (hσ : knChain σ) (hw : w ∈ σ) (hne : (σ.erase w).Nonempty)
    (htop : knTop σ ⊆ knImg (σ.erase w) L) : w ∈ knIn σ L :=
  knMem_in.mpr ⟨hw, ⟨⟨hne, fun x hx => hσ.2.1 x (Finset.mem_of_mem_erase hx),
    fun a ha b hb => hσ.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩,
    (knTop_sup_le _ fun _ hx =>
      knMem_subset_top σ (Finset.mem_of_mem_erase hx)).trans htop⟩, htop⟩

private theorem knLooseRepeat_in_of_pair {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (w w' : Finset (Bool × Fin n)) (hw : w ∈ σ) (hw' : w' ∈ σ)
    (hne : w' ≠ w) (heq : L w = L w') : w ∈ knIn σ L := by
  have hwe : w' ∈ σ.erase w := Finset.mem_erase.mpr ⟨hne, hw'⟩
  refine knMem_in_of_subset h.1.1 hw ⟨w', hwe⟩ (h.1.2.trans fun ℓ hℓ => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hℓ
  by_cases hxw : x = w
  · exact Finset.mem_image.mpr ⟨w', hwe, by rw [hxw, heq]⟩
  · exact Finset.mem_image_of_mem L (Finset.mem_erase.mpr ⟨hxw, hx⟩)

private theorem knLooseRepeat_in {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (w1 w2 : Finset (Bool × Fin n)) (hw1 : w1 ∈ σ) (hw2 : w2 ∈ σ)
    (hne : w1 ≠ w2) (heq12 : L w1 = L w2) :
    knIn σ L = {w1, w2} := by
  ext w
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    obtain ⟨hwm, _, htopsub⟩ := knMem_in.mp hw
    by_contra! hcon
    have hle : (knTop σ).card ≤ ((σ.erase w).image L).card := Finset.card_le_card htopsub
    have herase := Finset.card_erase_add_one hwm
    have hcard := h.2
    have hinj : Set.InjOn L (σ.erase w) :=
      Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (by omega))
    exact hne (hinj (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcon.1.symm, hw1⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcon.2.symm, hw2⟩)) heq12)
  · rintro (rfl | rfl)
    · exact knLooseRepeat_in_of_pair σ L h w w2 hw1 hw2 hne.symm heq12
    · exact knLooseRepeat_in_of_pair σ L h w w1 hw2 hw1 hne heq12.symm

private theorem knLooseRepeat_degree {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (him : (knImg σ L).card = (knTop σ).card) : (knG L).degree σ = 2 := by
  obtain ⟨w1, hw1, w2, hw2, hne, heq12⟩ := Finset.exists_ne_map_eq_of_card_image_lt
    (him.trans_lt (h.2 ▸ Nat.lt_succ_self _) : (σ.image L).card < σ.card)
  rw [knDegree_eq σ L h.1, knLooseRepeat_no_out σ L h him,
    knLooseRepeat_in σ L h w1 w2 hw1 hw2 hne heq12, Finset.card_empty, Finset.card_pair hne]

private theorem knFresh_neg_top {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (hnc : knNoCompl L)
    (w : Finset (Bool × Fin n)) (hwσ : w ∈ σ)
    (ℓ : Bool × Fin n) (hwl : L w = ℓ) :
    knNegLabel ℓ ∉ knTop σ := by
  classical
  have hchain : knChain σ := h.1.1
  have hcons : ∀ x ∈ σ, knConsistent x := hchain.2.1
  have hisch : knIsChain σ := hchain.2.2
  have hsub : knTop σ ⊆ knImg σ L := h.1.2
  intro hmem
  have hmem2 : knNegLabel ℓ ∈ knImg σ L := hsub hmem
  obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp hmem2
  have hcomp := hisch x hx w hwσ
  have hxlw : L x = knNegLabel (L w) := by
    rw [hwl]
    exact hxl
  rcases hcomp with hsub2 | hsub2
  · have hncx := hnc x w (hcons x hx) (hcons w hwσ) hsub2
    apply hncx
    rw [hxlw, knNegLabel_invol_apply]
  · have hncx := hnc w x (hcons w hwσ) (hcons x hx) hsub2
    exact hncx hxlw

private theorem knFresh_insert_cons {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (hnc : knNoCompl L)
    (w : Finset (Bool × Fin n)) (hwσ : w ∈ σ)
    (ℓ : Bool × Fin n) (hwl : L w = ℓ) (hℓtop : ℓ ∉ knTop σ) :
    knConsistent (insert ℓ (knTop σ)) := by
  classical
  have hchain : knChain σ := h.1.1
  have htopmem : knTop σ ∈ σ := knChain_top_mem σ hchain
  have hconTop : knConsistent (knTop σ) := hchain.2.1 _ htopmem
  have hnegtop : knNegLabel ℓ ∉ knTop σ :=
    knFresh_neg_top σ L h hnc w hwσ ℓ hwl
  intro l hl hnl
  rw [Finset.mem_insert] at hl hnl
  rcases hl with heq | hl
  · rw [heq] at hnl
    rcases hnl with hnl | hnl
    · have hne2 : knNegLabel ℓ ≠ ℓ := by
        obtain ⟨b, i⟩ := ℓ
        cases b <;> simp [knNegLabel]
      exact hne2 hnl
    · exact hnegtop hnl
  · rcases hnl with hnl | hnl
    · have h2 : knNegLabel ℓ = l := by
        rw [← hnl, knNegLabel_invol_apply]
      rw [h2] at hnegtop
      exact hnegtop hl
    · exact hconTop l hl hnl

private theorem knLooseFresh_out {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (hnc : knNoCompl L)
    (w : Finset (Bool × Fin n)) (hwσ : w ∈ σ)
    (ℓ : Bool × Fin n) (hwl : L w = ℓ) (hℓtop : ℓ ∉ knTop σ)
    (hfresh : knImg σ L = insert ℓ (knTop σ)) :
    knOut σ L = {insert ℓ (knTop σ)} := by
  have hcardI : (insert ℓ (knTop σ)).card = (knTop σ).card + 1 :=
    Finset.card_insert_of_notMem hℓtop
  have hnem : ∀ x ∈ σ, x.card < (insert ℓ (knTop σ)).card := fun x hx => by
    have hle := Finset.card_le_card (knMem_subset_top σ hx)
    omega
  ext v
  rw [Finset.mem_singleton, knMem_out, hfresh]
  constructor
  · rintro ⟨hvn, hchainI, htopI⟩
    have hcard := knChain_card_le _ hchainI
    rw [Finset.card_insert_of_notMem hvn, h.2] at hcard
    have heq := Finset.eq_of_subset_of_card_le htopI (by omega)
    have hmem := knChain_top_mem _ hchainI
    rw [heq, Finset.mem_insert] at hmem
    exact (hmem.resolve_right fun hcon => (hnem _ hcon).false).symm
  · rintro rfl
    refine ⟨fun hcon => (hnem _ hcon).false,
      knChain_insert σ h.1.1 (knFresh_insert_cons σ L h hnc w hwσ ℓ hwl hℓtop) fun x hx =>
        Or.inl ((knMem_subset_top σ hx).trans (Finset.subset_insert ℓ _)), ?_⟩
    rw [knTop_insert_of_supset _ _ (Finset.subset_insert ℓ _)]

private theorem knLooseFresh_in_sub {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (w : Finset (Bool × Fin n)) (hw : w ∈ σ)
    (ℓ : Bool × Fin n) (hwl : L w = ℓ) (hℓtop : ℓ ∉ knTop σ)
    {u : Finset (Bool × Fin n)} (hu : u ∈ knIn σ L) : u = w := by
  classical
  have hcard : σ.card = (knTop σ).card + 1 := h.2
  rw [knMem_in] at hu
  obtain ⟨hum, _, htopsub⟩ := hu
  have himg_eq : knImg (σ.erase u) L = knTop σ := by
    have hle : (knImg (σ.erase u) L).card ≤ (knTop σ).card := by
      calc (knImg (σ.erase u) L).card ≤ (σ.erase u).card := by
              unfold knImg
              exact Finset.card_image_le
        _ = σ.card - 1 := Finset.card_erase_of_mem hum
        _ = (knTop σ).card := by omega
    exact (Finset.eq_of_subset_of_card_le htopsub hle).symm
  by_contra hne2
  have hwu : w ∈ σ.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne2, hw⟩
  have hmem : L w ∈ knImg (σ.erase u) L := Finset.mem_image.mpr ⟨w, hwu, rfl⟩
  rw [himg_eq, hwl] at hmem
  exact hℓtop hmem

private theorem knLooseFresh_mem_in {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (w : Finset (Bool × Fin n)) (hw : w ∈ σ)
    (ℓ : Bool × Fin n) (hwl : L w = ℓ) (hℓtop : ℓ ∉ knTop σ)
    (hne : (σ.erase w).Nonempty) : w ∈ knIn σ L := by
  subst hwl
  exact knMem_in_of_subset h.1.1 hw hne fun m hm =>
    Finset.erase_image_subset_image_erase L σ w
      (Finset.mem_erase.mpr ⟨fun hmw => hℓtop (hmw ▸ hm), h.1.2 hm⟩)

private theorem knLooseFresh_erase_empty {n : ℕ}
    (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (w : Finset (Bool × Fin n)) (hw : w ∈ σ) :
    (σ.erase w = ∅) ↔ σ = {∅} := by
  have hempty := knLoose_empty_mem σ L h
  rw [Finset.erase_eq_empty_iff, or_iff_right (Finset.ne_empty_of_mem hw)]
  constructor <;> intro hσ <;> rw [hσ, Finset.mem_singleton] at hw hempty
  · rw [hσ, hempty]
  · rw [hσ, hw]

private theorem knLooseFresh_degree {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (h : knLoose σ L)
    (him : (knImg σ L).card = (knTop σ).card + 1) (hnc : knNoCompl L) :
    ((knG L).degree σ = 1 ∧ σ = {∅}) ∨ ((knG L).degree σ = 2 ∧ σ ≠ {∅}) := by
  obtain ⟨ℓ, hℓtop, hfresh⟩ := Finset.exists_eq_insert_iff.mpr ⟨h.1.2, him.symm⟩
  obtain ⟨w, hwσ, hwl⟩ := Finset.mem_image.mp
    (hfresh ▸ Finset.mem_insert_self ℓ (knTop σ) : ℓ ∈ knImg σ L)
  have hsub : ∀ u ∈ knIn σ L, u = w := fun u hu =>
    knLooseFresh_in_sub σ L h w hwσ ℓ hwl hℓtop hu
  rw [knDegree_eq σ L h.1, knLooseFresh_out σ L h hnc w hwσ ℓ hwl hℓtop hfresh.symm,
    Finset.card_singleton, Ne, ← knLooseFresh_erase_empty σ L h w hwσ]
  by_cases herase : σ.erase w = ∅
  · have hin : knIn σ L = ∅ := Finset.eq_empty_of_forall_notMem fun u hu =>
      (knMem_in.mp hu).2.1.1.1.ne_empty (hsub u hu ▸ herase)
    exact Or.inl ⟨by rw [hin, Finset.card_empty], herase⟩
  · refine Or.inr ⟨?_, herase⟩
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨knLooseFresh_mem_in σ L h w hwσ ℓ hwl hℓtop
      (Finset.nonempty_iff_ne_empty.mpr herase), hsub⟩, Finset.card_singleton]

private theorem knTop_singleton_empty {n : ℕ} :
    knTop ({∅} : Finset (Finset (Bool × Fin n))) = ∅ := by
  classical
  have hsup : (({∅} : Finset (Finset (Bool × Fin n))).sup id) = id ∅ :=
    Finset.sup_singleton
  have hid : id (∅ : Finset (Bool × Fin n)) = ∅ := rfl
  unfold knTop
  rw [hsup, hid]

private theorem knEmptySingleton_chain {n : ℕ} :
    knChain ({∅} : Finset (Finset (Bool × Fin n))) := by
  classical
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    intro l hl
    exact False.elim (Finset.notMem_empty l hl)
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact Or.inl Subset.rfl

private theorem knEmptySingleton_happy {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    knHappy ({∅} : Finset (Finset (Bool × Fin n))) L := by
  classical
  refine ⟨knEmptySingleton_chain, ?_⟩
  rw [knTop_singleton_empty]
  exact Finset.empty_subset _

private theorem knEmptySingleton_loose {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    knLoose ({∅} : Finset (Finset (Bool × Fin n))) L := by
  classical
  refine ⟨knEmptySingleton_happy L, ?_⟩
  have h1 : ({∅} : Finset (Finset (Bool × Fin n))).card = 1 :=
    Finset.card_singleton _
  have h0 : (knTop ({∅} : Finset (Finset (Bool × Fin n)))).card = 0 := by
    rw [knTop_singleton_empty, Finset.card_empty]
  omega

private theorem knOddDegree {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hnc : knNoCompl L)
    (σ : Finset (Finset (Bool × Fin n))) :
    Odd ((knG L).degree σ) ↔ σ = {∅} ∨ (knTight σ L ∧ ∅ ∉ σ) := by
  classical
  by_cases hhappy : knHappy σ L
  · obtain hcard_eq := knHappy_card_eq σ L hhappy
    rcases hcard_eq with htight_card | hloose_card
    · have htight : knTight σ L := ⟨hhappy, htight_card⟩
      have hdeg := knTight_degree σ L htight
      have hnotsingle : σ ≠ {∅} := by
        intro hcon
        rw [hcon, Finset.card_singleton, knTop_singleton_empty,
          Finset.card_empty] at htight_card
        omega
      constructor
      · intro hodd
        right
        refine ⟨htight, ?_⟩
        rcases hdeg with ⟨h1, hnem⟩ | ⟨h2, _⟩
        · exact hnem
        · exfalso
          rw [h2] at hodd
          exact (by decide : ¬ Odd 2) hodd
      · intro hdisj
        rcases hdisj with hsingle | ⟨_, hnem⟩
        · exact absurd hsingle hnotsingle
        · rcases hdeg with ⟨h1, _⟩ | ⟨_, hmem⟩
          · rw [h1]
            exact odd_one
          · exact absurd hmem hnem
    · have hloose : knLoose σ L := ⟨hhappy, hloose_card⟩
      have him_le : (knImg σ L).card ≤ σ.card := by
        unfold knImg
        exact Finset.card_image_le
      have htop_le : (knTop σ).card ≤ (knImg σ L).card :=
        Finset.card_le_card hhappy.2
      by_cases him_eq : (knImg σ L).card = (knTop σ).card
      · have hdeg2 := knLooseRepeat_degree σ L hloose him_eq
        have hnotsingle : σ ≠ {∅} := by
          intro hcon
          rw [hcon] at him_eq
          rw [knTop_singleton_empty, Finset.card_empty] at him_eq
          have himg1 : (knImg ({∅} : Finset (Finset (Bool × Fin n))) L).card = 1 := by
            unfold knImg
            rw [Finset.image_singleton, Finset.card_singleton]
          omega
        constructor
        · intro hodd
          rw [hdeg2] at hodd
          exact absurd hodd (by decide : ¬ Odd 2)
        · intro hdisj
          rcases hdisj with hsingle | ⟨htight2, _⟩
          · exact absurd hsingle hnotsingle
          · obtain ⟨_, htcard⟩ := htight2
            omega
      · have him2 : (knImg σ L).card = (knTop σ).card + 1 := by omega
        have hdeg := knLooseFresh_degree σ L hloose him2 hnc
        constructor
        · intro hodd
          rcases hdeg with ⟨h1, hsingle⟩ | ⟨h2, _⟩
          · exact Or.inl hsingle
          · exfalso
            rw [h2] at hodd
            exact absurd hodd (by decide : ¬ Odd 2)
        · intro hdisj
          rcases hdisj with hsingle | ⟨htight2, hnem⟩
          · rcases hdeg with ⟨h1, _⟩ | ⟨_, hne2⟩
            · rw [h1]
              exact odd_one
            · exact absurd hsingle hne2
          · obtain ⟨_, htcard⟩ := htight2
            omega
  · have hdeg0 := knDegree_nothappy σ L hhappy
    have hnotsingle : σ ≠ {∅} := by
      intro hcon
      rw [hcon] at hhappy
      exact hhappy (knEmptySingleton_happy L)
    constructor
    · intro hodd
      rw [hdeg0] at hodd
      exact absurd hodd (by decide : ¬ Odd (0 : ℕ))
    · intro hdisj
      rcases hdisj with hsingle | ⟨htight2, _⟩
      · exact absurd hsingle hnotsingle
      · exact absurd htight2.1 hhappy

private theorem knNegLabel_snd {n : ℕ} (m : Bool × Fin n) :
    (knNegLabel m).2 = m.2 := rfl

private theorem knNegCell_injective {n : ℕ} :
    Function.Injective (@knNegCell n) :=
  Function.Involutive.injective (fun x => knNegCell_invol x)

private theorem knNegCell_mono {n : ℕ} {x y : Finset (Bool × Fin n)}
    (h : x ⊆ y) : knNegCell x ⊆ knNegCell y := by
  classical
  intro l hl
  obtain ⟨m, hm, hml⟩ := knMem_negCell.mp hl
  rw [← hml]
  exact knNegLabel_mem_negCell (h hm)

private theorem knNegCell_consistent {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) : knConsistent (knNegCell x) := by
  classical
  intro l hl hnl
  obtain ⟨m, hm, hml⟩ := knMem_negCell.mp hl
  obtain ⟨m', hm', hm'l⟩ := knMem_negCell.mp hnl
  have hme : m' = l := knNegLabel_inj hm'l
  have hmem : knNegLabel m ∈ x := by
    rw [hml]
    rw [hme] at hm'
    exact hm'
  exact hcons m hm hmem

private theorem knNegTop {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) :
    knTop (σ.image knNegCell) = knNegCell (knTop σ) := by
  classical
  apply le_antisymm
  · apply knTop_sup_le
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    exact knNegCell_mono (knMem_subset_top σ hx)
  · have hmem : knNegCell (knTop σ) ∈ σ.image knNegCell :=
      Finset.mem_image.mpr ⟨knTop σ, knChain_top_mem σ h, rfl⟩
    exact knMem_subset_top _ hmem

private theorem knNegChain {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : knChain (σ.image knNegCell) := by
  classical
  obtain ⟨hne, hcons, hisch⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨knNegCell x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    exact knNegCell_consistent (hcons x hx)
  · intro a ha b hb
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hb
    rcases hisch x hx z hz with hsub | hsub
    · left
      rw [← hxy, ← hzy]
      exact knNegCell_mono hsub
    · right
      rw [← hxy, ← hzy]
      exact knNegCell_mono hsub

private theorem knNegTight {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hanti : knAntipodal L)
    (h : knTight σ L) (hne : ∀ x ∈ σ, x.Nonempty) :
    knTight (σ.image knNegCell) L := by
  classical
  obtain ⟨⟨hchain, hsub⟩, hcard⟩ := h
  have hchainI := knNegChain σ hchain
  have htopI : knTop (σ.image knNegCell) = knNegCell (knTop σ) :=
    knNegTop σ hchain
  have himgI : knImg (σ.image knNegCell) L = knNegCell (knImg σ L) := by
    ext ℓ
    constructor
    · intro hm
      obtain ⟨y, hy, hyl⟩ := Finset.mem_image.mp hm
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      have hxL : L (knNegCell x) = knNegLabel (L x) :=
        hanti x (hchain.2.1 x hx) (hne x hx)
      rw [← hxy] at hyl
      rw [hxL] at hyl
      have hmem : knNegLabel (L x) ∈ knNegCell (knImg σ L) :=
        knNegLabel_mem_negCell (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rwa [hyl] at hmem
    · intro hm
      obtain ⟨m, hm2, hml⟩ := knMem_negCell.mp hm
      obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hm2
      have hxL : L (knNegCell x) = knNegLabel (L x) :=
        hanti x (hchain.2.1 x hx) (hne x hx)
      have hmemI : knNegCell x ∈ σ.image knNegCell :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmemL : L (knNegCell x) ∈ knImg (σ.image knNegCell) L :=
        Finset.mem_image.mpr ⟨knNegCell x, hmemI, rfl⟩
      rw [hxL, hxm, hml] at hmemL
      exact hmemL
  refine ⟨⟨hchainI, ?_⟩, ?_⟩
  · rw [htopI, himgI]
    exact knNegCell_mono hsub
  · rw [htopI, knNegCell_card,
      Finset.card_image_of_injective σ knNegCell_injective]
    exact hcard

private theorem knNegImage_invol {n : ℕ} (σ : Finset (Finset (Bool × Fin n))) :
    (σ.image knNegCell).image knNegCell = σ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hy
    have h2 : knNegCell y = z := by
      rw [← hyz]
      exact knNegCell_invol z
    rw [← hxy, h2]
    exact hz
  · intro hx
    exact Finset.mem_image.mpr
      ⟨knNegCell x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, knNegCell_invol x⟩

open Classical in
private noncomputable def knTightSet {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    Finset (Finset (Finset (Bool × Fin n))) :=
  Finset.univ.filter (fun σ => knTight σ L ∧ ∅ ∉ σ)

private theorem knMem_tightSet {n : ℕ} {σ : Finset (Finset (Bool × Fin n))}
    {L : Finset (Bool × Fin n) → Bool × Fin n} :
    σ ∈ knTightSet L ↔ knTight σ L ∧ ∅ ∉ σ := by
  classical
  unfold knTightSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem knPairing {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hanti : knAntipodal L) :
    Even (knTightSet L).card := by
  have hsum : ∑ _σ ∈ knTightSet L, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun σ _ => σ.image knNegCell) (fun _ _ => by decide)
      (fun σ hσ _ heq => ?_) (fun σ hσ => ?_) (fun σ _ => knNegImage_invol σ)
    · have htight := (knMem_tightSet.mp hσ).1
      have hchain := htight.1.1
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (knTight_top_card_pos σ L htight)
      have hneg := knNegLabel_mem_negCell hl
      rw [← knNegTop σ hchain, heq] at hneg
      exact hchain.2.1 _ (knChain_top_mem σ hchain) l hl hneg
    · obtain ⟨htight, hnem⟩ := knMem_tightSet.mp hσ
      refine knMem_tightSet.mpr ⟨knNegTight σ L hanti htight fun x hx =>
        Finset.nonempty_iff_ne_empty.mpr fun he => hnem (he ▸ hx), fun hcon => ?_⟩
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hcon
      exact hnem (Finset.map_eq_empty.mp hxe ▸ hx)
  rwa [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hsum

private theorem knTucker {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hanti : knAntipodal L) :
    ∃ x y, knConsistent x ∧ knConsistent y ∧ x ⊆ y ∧
      L y = knNegLabel (L x) := by
  classical
  by_contra hcon
  have hnc : knNoCompl L := by
    intro x y hx hy hsub h_eq
    apply hcon
    exact ⟨x, y, hx, hy, hsub, h_eq⟩
  have hodd_eq : Finset.univ.filter (fun σ => Odd ((knG L).degree σ)) =
      insert {∅} (knTightSet L) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [knOddDegree L hnc σ, knMem_tightSet]
  have hnemT : ({∅} : Finset (Finset (Bool × Fin n))) ∉ knTightSet L := by
    rw [knMem_tightSet]
    intro hcon2
    obtain ⟨htight, _⟩ := hcon2
    obtain ⟨_, hcard⟩ := htight
    rw [Finset.card_singleton, knTop_singleton_empty,
      Finset.card_empty] at hcard
    omega
  have hcardS : (Finset.univ.filter (fun σ => Odd ((knG L).degree σ))).card =
      (knTightSet L).card + 1 := by
    rw [hodd_eq, Finset.card_insert_of_notMem hnemT]
  have hevenT := knPairing L hanti
  have hoddS : Odd (Finset.univ.filter
      (fun σ => Odd ((knG L).degree σ))).card := by
    rw [hcardS]
    exact Even.add_one hevenT
  have hevenS : Even (Finset.univ.filter
      (fun σ => Odd ((knG L).degree σ))).card :=
    SimpleGraph.even_card_odd_degree_vertices (knG L)
  exact (Nat.not_even_iff_odd.mpr hoddS) hevenS

private theorem knUpper_nonempty {n k : ℕ} (hk : 0 < k) (x : KneserVertex n k) :
    x.val.Nonempty :=
  Finset.card_pos.mp (by rw [x.property]; exact hk)

private def knUpperColorFn {n k : ℕ} (hk : 0 < k) (x : KneserVertex n k) :
    Fin (n - 2 * k + 1 + 1) :=
  ⟨min (x.val.min' (knUpper_nonempty hk x)).val (n - 2 * k + 1), by omega⟩

private theorem knUpperColoring {n k : ℕ} (hk : 0 < k) (h : 2 * k ≤ n) :
    (kneserGraph n k).Colorable (n - 2 * k + 1 + 1) := by
  refine ⟨SimpleGraph.Coloring.mk (knUpperColorFn hk) ?_⟩
  rintro v w ⟨hdisj, _⟩ heq
  have hval : min (v.val.min' (knUpper_nonempty hk v)).val (n - 2 * k + 1) =
      min (w.val.min' (knUpper_nonempty hk w)).val (n - 2 * k + 1) := congrArg Fin.val heq
  have hne := Fin.val_ne_of_ne (Finset.disjoint_iff_ne.mp hdisj
    _ (v.val.min'_mem (knUpper_nonempty hk v)) _ (w.val.min'_mem (knUpper_nonempty hk w)))
  have hsub : v.val ∪ w.val ⊆ Finset.Ici (⟨n - 2 * k + 1, by omega⟩ : Fin n) := by
    intro a ha
    refine Finset.mem_Ici.mpr (Fin.le_def.mpr (?_ : n - 2 * k + 1 ≤ a.val))
    rcases Finset.mem_union.mp ha with ha | ha
    · have hle := Fin.le_def.mp (v.val.min'_le a ha)
      omega
    · have hle := Fin.le_def.mp (w.val.min'_le a ha)
      omega
  have hcard : k + k ≤ n - (n - 2 * k + 1) := by
    simpa only [Finset.card_union_of_disjoint hdisj, v.property, w.property, Fin.card_Ici]
      using Finset.card_mono hsub
  omega

private def knCp {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (A : Finset (Fin n)) : ℕ :=
  if h : A.card = k then (C ⟨A, h⟩).val + 1 else 0

private theorem knCp_eq {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    {A : Finset (Fin n)} (h : A.card = k) :
    knCp C A = (C ⟨A, h⟩).val + 1 :=
  dite_eq_left h

private theorem knCp_ne {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    {A : Finset (Fin n)} (h : A.card ≠ k) : knCp C A = 0 :=
  dite_eq_right h

private def knPos {n : ℕ} (x : Finset (Bool × Fin n)) : Finset (Fin n) :=
  (x.filter (fun l => l.1 = true)).image Prod.snd

private def knNegIdx {n : ℕ} (x : Finset (Bool × Fin n)) : Finset (Fin n) :=
  (x.filter (fun l => l.1 = false)).image Prod.snd

private def knFp {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) : ℕ :=
  (Finset.powersetCard k (knPos x)).sup (knCp C)

private def knFm {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) : ℕ :=
  (Finset.powersetCard k (knNegIdx x)).sup (knCp C)

private theorem knPos_negCell {n : ℕ} (x : Finset (Bool × Fin n)) :
    knPos (knNegCell x) = knNegIdx x := by
  rw [knPos, knNegCell, Finset.filter_map, Finset.map_eq_image, Finset.image_image]
  exact congrArg (Finset.image Prod.snd)
    (Finset.filter_congr fun l _ => by simp [knNegLabelEmb, knNegLabel])

private theorem knNegIdx_negCell {n : ℕ} (x : Finset (Bool × Fin n)) :
    knNegIdx (knNegCell x) = knPos x := by
  rw [← knPos_negCell, knNegCell_invol]

private theorem knFp_le {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) : knFp C x ≤ N := by
  unfold knFp
  rw [Finset.sup_le_iff]
  intro B _
  by_cases hB : B.card = k
  · rw [knCp_eq C hB]
    have hlt := (C ⟨B, hB⟩).isLt
    omega
  · rw [knCp_ne C hB]
    exact Nat.zero_le N

private theorem knFm_le {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) : knFm C x ≤ N := by
  unfold knFm
  rw [Finset.sup_le_iff]
  intro B _
  by_cases hB : B.card = k
  · rw [knCp_eq C hB]
    have hlt := (C ⟨B, hB⟩).isLt
    omega
  · rw [knCp_ne C hB]
    exact Nat.zero_le N

private theorem knPos_mono {n : ℕ} {x y : Finset (Bool × Fin n)}
    (h : x ⊆ y) : knPos x ⊆ knPos y :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

private theorem knNegIdx_mono {n : ℕ} {x y : Finset (Bool × Fin n)}
    (h : x ⊆ y) : knNegIdx x ⊆ knNegIdx y :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

private theorem knFp_mono {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    {x y : Finset (Bool × Fin n)} (h : x ⊆ y) : knFp C x ≤ knFp C y :=
  Finset.sup_mono (Finset.powersetCard_mono (knPos_mono h))

private theorem knFm_mono {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    {x y : Finset (Bool × Fin n)} (h : x ⊆ y) : knFm C x ≤ knFm C y :=
  Finset.sup_mono (Finset.powersetCard_mono (knNegIdx_mono h))

private theorem knConsistent_snd_inj {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) {l₁ l₂ : Bool × Fin n}
    (h₁ : l₁ ∈ x) (h₂ : l₂ ∈ x) (hsnd : l₁.2 = l₂.2) : l₁ = l₂ := by
  by_cases hb : l₁.1 = l₂.1
  · exact Prod.ext hb hsnd
  · exfalso
    have hnb : l₂.1 = !l₁.1 := by
      cases h₁b : l₁.1 <;> cases h₂b : l₂.1 <;> simp_all
    have hneg : l₂ = knNegLabel l₁ := by
      have e1 : l₂ = (l₂.1, l₂.2) := Prod.mk.eta.symm
      have e2 : knNegLabel l₁ = ((!l₁.1), l₁.2) := rfl
      rw [e1, e2, hnb, hsnd]
    exact hcons l₁ h₁ (hneg ▸ h₂)

private theorem knFilterPos_injOn {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) :
    Set.InjOn Prod.snd (↑(x.filter (fun l => l.1 = true)) :
      Set (Bool × Fin n)) := by
  intro a ha b hb hab
  exact knConsistent_snd_inj hcons (Finset.mem_of_mem_filter _
    (Finset.mem_coe.mp ha)) (Finset.mem_of_mem_filter _
    (Finset.mem_coe.mp hb)) hab

private theorem knFilterNeg_injOn {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) :
    Set.InjOn Prod.snd (↑(x.filter (fun l => l.1 = false)) :
      Set (Bool × Fin n)) := by
  intro a ha b hb hab
  exact knConsistent_snd_inj hcons (Finset.mem_of_mem_filter _
    (Finset.mem_coe.mp ha)) (Finset.mem_of_mem_filter _
    (Finset.mem_coe.mp hb)) hab

private theorem knConsistent_card_eq {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) :
    x.card = (knPos x).card + (knNegIdx x).card := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := x) (fun l => l.1 = true)
  have hneg : x.filter (fun l => ¬ l.1 = true) =
      x.filter (fun l => l.1 = false) := by
    apply Finset.filter_congr
    intro l _
    simp only [Bool.not_eq_true]
  rw [hneg] at hpart
  have hp : (knPos x).card = (x.filter (fun l => l.1 = true)).card := by
    unfold knPos
    exact Finset.card_image_of_injOn (knFilterPos_injOn hcons)
  have hq : (knNegIdx x).card = (x.filter (fun l => l.1 = false)).card := by
    unfold knNegIdx
    exact Finset.card_image_of_injOn (knFilterNeg_injOn hcons)
  omega

private theorem knPos_neg_disjoint {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) :
    Disjoint (knPos x) (knNegIdx x) := by
  classical
  rw [Finset.disjoint_left]
  intro i hiP hiN
  obtain ⟨l, hl, hll⟩ := Finset.mem_image.mp hiP
  obtain ⟨m, hm, hmm⟩ := Finset.mem_image.mp hiN
  have hl1 : l.1 = true := (Finset.mem_filter.mp hl).2
  have hm1 : m.1 = false := (Finset.mem_filter.mp hm).2
  have hle : l = (true, i) := Prod.ext hl1 hll
  have hme : m = (false, i) := Prod.ext hm1 hmm
  have hlt : (true, i) ∈ x := hle ▸ Finset.mem_of_mem_filter _ hl
  have hmt : (false, i) ∈ x := hme ▸ Finset.mem_of_mem_filter _ hm
  have hneg : knNegLabel (true, i) = (false, i) := rfl
  exact hcons _ hlt (hneg ▸ hmt)

private theorem knFpFm {n k N : ℕ} (C : (kneserGraph n k).Coloring (Fin N))
    (hk : 0 < k) {x : Finset (Bool × Fin n)} (hcons : knConsistent x)
    (heq : knFp C x = knFm C x) : knFp C x = 0 := by
  by_contra hpos
  obtain ⟨A, hA, hAsup⟩ := Finset.exists_mem_eq_sup (Finset.powersetCard k (knPos x))
    (Finset.nonempty_iff_ne_empty.mpr fun h => hpos (by simp [knFp, h])) (knCp C)
  obtain ⟨B, hB, hBsup⟩ := Finset.exists_mem_eq_sup (Finset.powersetCard k (knNegIdx x))
    (Finset.nonempty_iff_ne_empty.mpr fun h => hpos (by simp [heq, knFm, h])) (knCp C)
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
  have hdisj : Disjoint A B := (knPos_neg_disjoint hcons).mono hAsub hBsub
  have hne : A ≠ B := by
    rintro rfl
    rw [disjoint_self.mp hdisj] at hAcard
    exact hk.ne hAcard
  have hadj : (kneserGraph n k).Adj ⟨A, hAcard⟩ ⟨B, hBcard⟩ :=
    ⟨hdisj, fun h => hne (congrArg Subtype.val h)⟩
  have hcol : knCp C A = knCp C B := hAsup.symm.trans (heq.trans hBsup)
  rw [knCp_eq C hAcard, knCp_eq C hBcard] at hcol
  exact C.valid hadj (Fin.ext (Nat.succ.inj hcol))

private theorem knCp_pos_of_card {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    {A : Finset (Fin n)} (h : A.card = k) : 0 < knCp C A := by
  rw [knCp_eq C h]
  omega

private theorem knPos_card_lt_of_fp_zero {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    {x : Finset (Bool × Fin n)} (h0 : knFp C x = 0) :
    (knPos x).card < k := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcon
  have hmem : A ∈ Finset.powersetCard k (knPos x) :=
    Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
  have hle : knCp C A ≤ knFp C x := Finset.le_sup hmem
  have hpos := knCp_pos_of_card C hAcard
  omega

private theorem knNegIdx_card_lt_of_fm_zero {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    {x : Finset (Bool × Fin n)} (h0 : knFm C x = 0) :
    (knNegIdx x).card < k := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcon
  have hmem : A ∈ Finset.powersetCard k (knNegIdx x) :=
    Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
  have hle : knCp C A ≤ knFm C x := Finset.le_sup hmem
  have hpos := knCp_pos_of_card C hAcard
  omega

private theorem knLargeIdx_lt {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n)
    (f : ℕ) (hf1 : 1 ≤ f) (hfN : f ≤ n - 2 * k + 1) :
    (f - 1) + 2 * (k - 1) < n := by
  omega

private theorem knMinLt {n : ℕ} (a : ℕ) (hn : 0 < n) :
    min a (n - 1) < n := by
  have h := Nat.min_le_right a (n - 1)
  omega

private def knMinIdx {n : ℕ} (x : Finset (Bool × Fin n))
    (hne : x.Nonempty) : Fin n :=
  (x.image Prod.snd).min' (hne.image _)

private theorem knMinIdx_mem {n : ℕ} {x : Finset (Bool × Fin n)}
    (hne : x.Nonempty) : knMinIdx x hne ∈ x.image Prod.snd :=
  Finset.min'_mem _ _

private theorem knMinIdx_le {n : ℕ} {x : Finset (Bool × Fin n)}
    (hne : x.Nonempty) {j : Fin n} (hj : j ∈ x.image Prod.snd) :
    knMinIdx x hne ≤ j :=
  Finset.min'_le _ _ hj

private theorem knNegCell_image_snd {n : ℕ} (x : Finset (Bool × Fin n)) :
    (knNegCell x).image Prod.snd = x.image Prod.snd := by
  rw [knNegCell, Finset.map_eq_image, Finset.image_image]
  rfl

private theorem knMinIdx_negCell {n : ℕ} {x : Finset (Bool × Fin n)}
    (hne : x.Nonempty) (hneN : (knNegCell x).Nonempty) :
    knMinIdx (knNegCell x) hneN = knMinIdx x hne := by
  classical
  have himg := knNegCell_image_snd x
  have hiN : knMinIdx (knNegCell x) hneN ∈ x.image Prod.snd := by
    have h := knMinIdx_mem hneN
    rwa [himg] at h
  have hi : knMinIdx x hne ∈ (knNegCell x).image Prod.snd := by
    have h := knMinIdx_mem hne
    rwa [← himg] at h
  exact le_antisymm (knMinIdx_le hneN hi) (knMinIdx_le hne hiN)

private theorem knTrue_mem_negCell {n : ℕ} {x : Finset (Bool × Fin n)}
    {i : Fin n} :
    (true, i) ∈ knNegCell x ↔ (false, i) ∈ x := by
  classical
  rw [knMem_negCell]
  constructor
  · rintro ⟨m, hm, hml⟩
    have h1 : m.1 = false := by
      have h := congrArg Prod.fst hml
      simpa [knNegLabel] using h
    have h2 : m.2 = i := by
      have h := congrArg Prod.snd hml
      simpa [knNegLabel] using h
    have hme : m = (false, i) := Prod.ext h1 h2
    rwa [hme] at hm
  · intro hm
    exact ⟨(false, i), hm, rfl⟩

private def knLabSmall {n : ℕ} (x : Finset (Bool × Fin n))
    (hne : x.Nonempty) (hn : 0 < n) : Bool × Fin n :=
  (decide ((true, knMinIdx x hne) ∈ x),
    ⟨min (x.card - 1) (n - 1), knMinLt _ hn⟩)

private def knLabLargePos {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hk : 0 < k) (h2 : 2 * k ≤ n) (x : Finset (Bool × Fin n))
    (hfp : 1 ≤ knFp C x) : Bool × Fin n :=
  (true, ⟨(knFp C x - 1) + 2 * (k - 1),
    knLargeIdx_lt hk h2 _ hfp (knFp_le C x)⟩)

private def knLabLargeNeg {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hk : 0 < k) (h2 : 2 * k ≤ n) (x : Finset (Bool × Fin n))
    (hfm : 1 ≤ knFm C x) : Bool × Fin n :=
  (false, ⟨(knFm C x - 1) + 2 * (k - 1),
    knLargeIdx_lt hk h2 _ hfm (knFm_le C x)⟩)

private def knLab {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n)
    (x : Finset (Bool × Fin n)) : Bool × Fin n :=
  if _hx : x = ∅ then (true, ⟨n - 1, by omega⟩)
  else if _hsmall : knFp C x = 0 ∧ knFm C x = 0 then
    knLabSmall x (Finset.nonempty_iff_ne_empty.mpr _hx) hn
  else if hpos : knFm C x < knFp C x then
    knLabLargePos C hk h2 x (by omega)
  else
    knLabLargeNeg C hk h2 x (by
      have hfm0 : knFm C x ≠ 0 := by
        intro h0
        apply _hsmall
        refine ⟨?_, h0⟩
        omega
      exact Nat.pos_of_ne_zero hfm0)

private theorem knLab_empty {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n) :
    knLab C hn hk h2 ∅ = (true, ⟨n - 1, by omega⟩) := by
  unfold knLab
  simp

private theorem knLab_small {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n)
    {x : Finset (Bool × Fin n)} (hne : x ≠ ∅)
    (hfp : knFp C x = 0) (hfm : knFm C x = 0) :
    knLab C hn hk h2 x =
      knLabSmall x (Finset.nonempty_iff_ne_empty.mpr hne) hn := by
  unfold knLab
  simp only [dite_eq_right hne,
    dite_eq_left (show knFp C x = 0 ∧ knFm C x = 0 from ⟨hfp, hfm⟩)]

private theorem knLab_large_pos {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n)
    {x : Finset (Bool × Fin n)} (hne : x ≠ ∅)
    (hlarge : ¬ (knFp C x = 0 ∧ knFm C x = 0))
    (hpos : knFm C x < knFp C x) (hfp : 1 ≤ knFp C x) :
    knLab C hn hk h2 x = knLabLargePos C hk h2 x hfp := by
  unfold knLab
  simp only [dite_eq_right hne, dite_eq_right hlarge, dite_eq_left hpos]

private theorem knLab_large_neg {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n)
    {x : Finset (Bool × Fin n)} (hne : x ≠ ∅)
    (hlarge : ¬ (knFp C x = 0 ∧ knFm C x = 0))
    (hneg : ¬ knFm C x < knFp C x) (hfm : 1 ≤ knFm C x) :
    knLab C hn hk h2 x = knLabLargeNeg C hk h2 x hfm := by
  unfold knLab
  simp only [dite_eq_right hne, dite_eq_right hlarge, dite_eq_right hneg]

private theorem knConsistent_bool_exact {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) {i : Fin n} (hi : i ∈ x.image Prod.snd) :
    ((true, i) ∈ x ∧ (false, i) ∉ x) ∨
      ((false, i) ∈ x ∧ (true, i) ∉ x) := by
  classical
  obtain ⟨l, hl, hli⟩ := Finset.mem_image.mp hi
  obtain ⟨b, j⟩ := l
  have hji : j = i := hli
  cases b with
  | false =>
    refine Or.inr ⟨hji ▸ hl, ?_⟩
    intro hcon
    have hcon' : (true, j) ∈ x := by rw [hji]; exact hcon
    have hneg : knNegLabel (false, j) = (true, j) := rfl
    exact hcons _ hl (hneg ▸ hcon')
  | true =>
    refine Or.inl ⟨hji ▸ hl, ?_⟩
    intro hcon
    have hcon' : (false, j) ∈ x := by rw [hji]; exact hcon
    have hpos : (true, j) ∈ x := hji ▸ hl
    have hneg : knNegLabel (true, j) = (false, j) := rfl
    exact hcons _ hpos (hneg ▸ hcon')

private theorem knLabSmall_fst {n : ℕ} {x : Finset (Bool × Fin n)}
    {hne : x.Nonempty} {hn : 0 < n} :
    (knLabSmall x hne hn).1 = decide ((true, knMinIdx x hne) ∈ x) := rfl

private theorem knLabSmall_snd_val {n : ℕ} {x : Finset (Bool × Fin n)}
    {hne : x.Nonempty} {hn : 0 < n} :
    ((knLabSmall x hne hn).2).val = min (x.card - 1) (n - 1) := rfl

private theorem knLabLargePos_fst {n k : ℕ}
    {C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1))}
    {hk : 0 < k} {h2 : 2 * k ≤ n} {x : Finset (Bool × Fin n)}
    {hfp : 1 ≤ knFp C x} :
    (knLabLargePos C hk h2 x hfp).1 = true := rfl

private theorem knLabLargePos_snd_val {n k : ℕ}
    {C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1))}
    {hk : 0 < k} {h2 : 2 * k ≤ n} {x : Finset (Bool × Fin n)}
    {hfp : 1 ≤ knFp C x} :
    ((knLabLargePos C hk h2 x hfp).2).val = (knFp C x - 1) + 2 * (k - 1) :=
  rfl

private theorem knLabLargeNeg_fst {n k : ℕ}
    {C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1))}
    {hk : 0 < k} {h2 : 2 * k ≤ n} {x : Finset (Bool × Fin n)}
    {hfm : 1 ≤ knFm C x} :
    (knLabLargeNeg C hk h2 x hfm).1 = false := rfl

private theorem knLabLargeNeg_snd_val {n k : ℕ}
    {C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1))}
    {hk : 0 < k} {h2 : 2 * k ≤ n} {x : Finset (Bool × Fin n)}
    {hfm : 1 ≤ knFm C x} :
    ((knLabLargeNeg C hk h2 x hfm).2).val = (knFm C x - 1) + 2 * (k - 1) :=
  rfl

private theorem knNegLabel_fst {n : ℕ} (l : Bool × Fin n) :
    (knNegLabel l).1 = !l.1 := rfl

private theorem knSmall_card_le {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    {x : Finset (Bool × Fin n)} (hcons : knConsistent x)
    (hfp : knFp C x = 0) (hfm : knFm C x = 0) :
    x.card ≤ 2 * k - 2 := by
  have hp := knPos_card_lt_of_fp_zero C hfp
  have hq := knNegIdx_card_lt_of_fm_zero C hfm
  have hc := knConsistent_card_eq hcons
  omega

private theorem knSmall_val_lt {n k : ℕ} (hk : 0 < k)
    {x : Finset (Bool × Fin n)} (xne : x.Nonempty)
    (hle : x.card ≤ 2 * k - 2) :
    min (x.card - 1) (n - 1) < 2 * (k - 1) := by
  have h1 : 1 ≤ x.card := Finset.one_le_card.mpr xne
  have h2m := Nat.min_le_left (x.card - 1) (n - 1)
  omega

private theorem knSmall_val_ne {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n)
    {x : Finset (Bool × Fin n)} (xne : x.Nonempty)
    (hle : x.card ≤ 2 * k - 2) :
    min (x.card - 1) (n - 1) ≠ n - 1 := by
  have h1 : 1 ≤ x.card := Finset.one_le_card.mpr xne
  have h2m := Nat.min_le_left (x.card - 1) (n - 1)
  omega

private theorem knLarge_val_le {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n)
    (f : ℕ) (hf1 : 1 ≤ f) (hfN : f ≤ n - 2 * k + 1) :
    (f - 1) + 2 * (k - 1) ≤ n - 2 := by
  omega

private theorem knLarge_val_ne {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n)
    (f : ℕ) (hf1 : 1 ≤ f) (hfN : f ≤ n - 2 * k + 1) :
    (f - 1) + 2 * (k - 1) ≠ n - 1 := by
  have hle := knLarge_val_le hk h2 f hf1 hfN
  omega

private theorem knLarge_or_small {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N)) (hk : 0 < k)
    {x : Finset (Bool × Fin n)} (hcons : knConsistent x) :
    (knFp C x = 0 ∧ knFm C x = 0) ∨
      knFm C x < knFp C x ∨ knFp C x < knFm C x := by
  by_cases heq : knFp C x = knFm C x
  · left
    have h0 := knFpFm C hk hcons heq
    exact ⟨h0, by omega⟩
  · right
    exact lt_or_gt_of_ne (Ne.symm heq)

private theorem knLab_noCompl_empty {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n)
    {y : Finset (Bool × Fin n)} (hconsY : knConsistent y)
    (heq : knLab C hn hk h2 y =
      knNegLabel (knLab C hn hk h2 ∅)) : False := by
  classical
  by_cases hy0 : y = ∅
  · subst hy0
    have hxL := knLab_empty C hn hk h2
    rw [hxL] at heq
    have hfst : (true : Bool) = !true := congrArg Prod.fst heq
    exact (by decide : ¬ ((true : Bool) = !true)) hfst
  · have hyNonempty : y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hy0
    have hval : ((knLab C hn hk h2 y).2).val = n - 1 := by
      have h := congrArg Fin.val (congrArg Prod.snd heq)
      rw [knLab_empty C hn hk h2] at h
      exact h
    rcases knLarge_or_small C hk hconsY with ⟨hfp0, hfm0⟩ | hpos | hneg
    · have hLyv : ((knLab C hn hk h2 y).2).val =
          min (y.card - 1) (n - 1) := by
        have hLy := knLab_small C hn hk h2 hy0 hfp0 hfm0
        simp only [hLy, knLabSmall_snd_val]
      have hne2 := knSmall_val_ne hk h2 hyNonempty
        (knSmall_card_le C hconsY hfp0 hfm0)
      omega
    · have hLyv : ((knLab C hn hk h2 y).2).val =
          (knFp C y - 1) + 2 * (k - 1) := by
        have hlarge : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_pos C hn hk h2 hy0 hlarge hpos (by omega)
        simp only [hLy, knLabLargePos_snd_val]
      have hne2 := knLarge_val_ne hk h2 (knFp C y) (by omega) (knFp_le C y)
      omega
    · have hLyv : ((knLab C hn hk h2 y).2).val =
          (knFm C y - 1) + 2 * (k - 1) := by
        have hlarge : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_neg C hn hk h2 hy0 hlarge (by omega)
          (by omega)
        simp only [hLy, knLabLargeNeg_snd_val]
      have hne2 := knLarge_val_ne hk h2 (knFm C y) (by omega) (knFm_le C y)
      omega

private theorem knLab_noCompl {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n) :
    knNoCompl (knLab C hn hk h2) := by
  classical
  intro x y hconsX hconsY hsub heq
  by_cases hx0 : x = ∅
  · subst hx0
    exact knLab_noCompl_empty C hn hk h2 hconsY heq
  · have hxNonempty : x.Nonempty := Finset.nonempty_iff_ne_empty.mpr hx0
    have hyne : y.Nonempty := by
      obtain ⟨l, hl⟩ := hxNonempty
      exact ⟨l, hsub hl⟩
    have hy0 : y ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hyne
    rcases knLarge_or_small C hk hconsX with ⟨hfp0, hfm0⟩ | hposX | hnegX
    · have hval := congrArg Fin.val (congrArg Prod.snd heq)
      rw [knNegLabel_snd] at hval
      rcases knLarge_or_small C hk hconsY with ⟨hfp0y, hfm0y⟩ | hposY | hnegY
      · have hLx := knLab_small C hn hk h2 hx0 hfp0 hfm0
        have hLy := knLab_small C hn hk h2 hy0 hfp0y hfm0y
        have hLxv : ((knLab C hn hk h2 x).2).val =
            min (x.card - 1) (n - 1) := by
          simp only [hLx, knLabSmall_snd_val]
        have hLyv : ((knLab C hn hk h2 y).2).val =
            min (y.card - 1) (n - 1) := by
          simp only [hLy, knLabSmall_snd_val]
        have hle_x := knSmall_card_le C hconsX hfp0 hfm0
        have hle_y := knSmall_card_le C hconsY hfp0y hfm0y
        have hx1 : 1 ≤ x.card := Finset.one_le_card.mpr hxNonempty
        have hy1 : 1 ≤ y.card := Finset.one_le_card.mpr hyne
        have hcardxy : x.card = y.card := by omega
        have hxy : x = y :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hfst : (knLab C hn hk h2 y).1 =
            !((knLab C hn hk h2 y).1) := by
          have h := congrArg Prod.fst heq
          rw [hxy] at h
          exact h
        cases hbx : (knLab C hn hk h2 y).1 with
        | true =>
          rw [hbx] at hfst
          exact (by decide : ¬ ((true : Bool) = !true)) hfst
        | false =>
          rw [hbx] at hfst
          exact (by decide : ¬ ((false : Bool) = !false)) hfst
      · have hLx := knLab_small C hn hk h2 hx0 hfp0 hfm0
        have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_pos C hn hk h2 hy0 hlargeY hposY
          (by omega)
        have hLxv : ((knLab C hn hk h2 x).2).val =
            min (x.card - 1) (n - 1) := by
          simp only [hLx, knLabSmall_snd_val]
        have hLyv : ((knLab C hn hk h2 y).2).val =
            (knFp C y - 1) + 2 * (k - 1) := by
          simp only [hLy, knLabLargePos_snd_val]
        have hlt := knSmall_val_lt hk hxNonempty
          (knSmall_card_le C hconsX hfp0 hfm0)
        have hge : 2 * (k - 1) ≤ (knFp C y - 1) + 2 * (k - 1) := by
          omega
        omega
      · have hLx := knLab_small C hn hk h2 hx0 hfp0 hfm0
        have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_neg C hn hk h2 hy0 hlargeY (by omega)
          (by omega)
        have hLxv : ((knLab C hn hk h2 x).2).val =
            min (x.card - 1) (n - 1) := by
          simp only [hLx, knLabSmall_snd_val]
        have hLyv : ((knLab C hn hk h2 y).2).val =
            (knFm C y - 1) + 2 * (k - 1) := by
          simp only [hLy, knLabLargeNeg_snd_val]
        have hlt := knSmall_val_lt hk hxNonempty
          (knSmall_card_le C hconsX hfp0 hfm0)
        have hge : 2 * (k - 1) ≤ (knFm C y - 1) + 2 * (k - 1) := by
          omega
        omega
    · have hlargeX : ¬ (knFp C x = 0 ∧ knFm C x = 0) := by
        intro hcon; omega
      have hLx := knLab_large_pos C hn hk h2 hx0 hlargeX hposX
        (by omega)
      rcases knLarge_or_small C hk hconsY with ⟨hfp0y, hfm0y⟩ | hposY | hnegY
      · have hfp_le : knFp C x ≤ knFp C y := knFp_mono C hsub
        have hfm_le : knFm C x ≤ knFm C y := knFm_mono C hsub
        omega
      · have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_pos C hn hk h2 hy0 hlargeY hposY
          (by omega)
        have hfst : (knLab C hn hk h2 y).1 =
            !((knLab C hn hk h2 x).1) :=
          congrArg Prod.fst heq
        rw [hLy, hLx, knLabLargePos_fst, knLabLargePos_fst] at hfst
        exact (by decide : ¬ ((true : Bool) = !true)) hfst
      · have hfp_le : knFp C x ≤ knFp C y := knFp_mono C hsub
        have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_neg C hn hk h2 hy0 hlargeY (by omega)
          (by omega)
        have hval := congrArg Fin.val (congrArg Prod.snd heq)
        rw [knNegLabel_snd] at hval
        have hLxv : ((knLab C hn hk h2 x).2).val =
            (knFp C x - 1) + 2 * (k - 1) := by
          simp only [hLx, knLabLargePos_snd_val]
        have hLyv : ((knLab C hn hk h2 y).2).val =
            (knFm C y - 1) + 2 * (k - 1) := by
          simp only [hLy, knLabLargeNeg_snd_val]
        omega
    · have hlargeX : ¬ (knFp C x = 0 ∧ knFm C x = 0) := by
        intro hcon; omega
      have hLx := knLab_large_neg C hn hk h2 hx0 hlargeX (by omega)
        (by omega)
      rcases knLarge_or_small C hk hconsY with ⟨hfp0y, hfm0y⟩ | hposY | hnegY
      · have hfp_le : knFp C x ≤ knFp C y := knFp_mono C hsub
        have hfm_le : knFm C x ≤ knFm C y := knFm_mono C hsub
        omega
      · have hfm_le : knFm C x ≤ knFm C y := knFm_mono C hsub
        have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_pos C hn hk h2 hy0 hlargeY hposY
          (by omega)
        have hval := congrArg Fin.val (congrArg Prod.snd heq)
        rw [knNegLabel_snd] at hval
        have hLxv : ((knLab C hn hk h2 x).2).val =
            (knFm C x - 1) + 2 * (k - 1) := by
          simp only [hLx, knLabLargeNeg_snd_val]
        have hLyv : ((knLab C hn hk h2 y).2).val =
            (knFp C y - 1) + 2 * (k - 1) := by
          simp only [hLy, knLabLargePos_snd_val]
        omega
      · have hlargeY : ¬ (knFp C y = 0 ∧ knFm C y = 0) := by
          intro hcon; omega
        have hLy := knLab_large_neg C hn hk h2 hy0 hlargeY (by omega)
          (by omega)
        have hfst : (knLab C hn hk h2 y).1 =
            !((knLab C hn hk h2 x).1) :=
          congrArg Prod.fst heq
        rw [hLy, hLx, knLabLargeNeg_fst, knLabLargeNeg_fst] at hfst
        exact (by decide : ¬ ((false : Bool) = !false)) hfst

private theorem knFp_negCell {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) :
    knFp C (knNegCell x) = knFm C x := by
  unfold knFp knFm
  rw [knPos_negCell]

private theorem knFm_negCell {n k N : ℕ}
    (C : (kneserGraph n k).Coloring (Fin N))
    (x : Finset (Bool × Fin n)) :
    knFm C (knNegCell x) = knFp C x := by
  unfold knFp knFm
  rw [knNegIdx_negCell]

private theorem knLab_antipodal {n k : ℕ}
    (C : (kneserGraph n k).Coloring (Fin (n - 2 * k + 1)))
    (hn : 0 < n) (hk : 0 < k) (h2 : 2 * k ≤ n) :
    knAntipodal (knLab C hn hk h2) := by
  classical
  intro x hcons hxne
  have hne : x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hxne
  have hcard : 0 < x.card := Finset.card_pos.mpr hxne
  have hneN : (knNegCell x).Nonempty := by
    apply Finset.card_pos.mp
    rw [knNegCell_card]
    exact hcard
  have hneN' : knNegCell x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hneN
  have hfpN : knFp C (knNegCell x) = knFm C x := knFp_negCell C x
  have hfmN : knFm C (knNegCell x) = knFp C x := knFm_negCell C x
  rcases knLarge_or_small C hk hcons with ⟨hfp0, hfm0⟩ | hpos | hneg
  · have hfpN0 : knFp C (knNegCell x) = 0 := by rw [hfpN]; exact hfm0
    have hfmN0 : knFm C (knNegCell x) = 0 := by rw [hfmN]; exact hfp0
    have hLx := knLab_small C hn hk h2 hne hfp0 hfm0
    have hLN := knLab_small C hn hk h2 hneN' hfpN0 hfmN0
    rw [hLx, hLN]
    apply Prod.ext
    · simp only [knLabSmall_fst, knNegLabel_fst, knLabSmall_fst,
        knMinIdx_negCell hxne hneN, knTrue_mem_negCell]
      rcases knConsistent_bool_exact hcons
        (knMinIdx_mem hxne) with ⟨ht, hf⟩ | ⟨hf, ht⟩
      · rw [decide_eq_false hf, decide_eq_true ht]
        rfl
      · rw [decide_eq_true hf, decide_eq_false ht]
        rfl
    · apply Fin.ext
      rw [knLabSmall_snd_val, knNegLabel_snd, knLabSmall_snd_val,
        knNegCell_card]
  · have hlarge : ¬ (knFp C x = 0 ∧ knFm C x = 0) := by intro hcon; omega
    have hfp1 : 1 ≤ knFp C x := by omega
    have hLx := knLab_large_pos C hn hk h2 hne hlarge hpos hfp1
    have hlargeN : ¬ (knFp C (knNegCell x) = 0 ∧
        knFm C (knNegCell x) = 0) := by
      rw [hfpN, hfmN]; intro hcon; omega
    have hnegN : ¬ knFm C (knNegCell x) < knFp C (knNegCell x) := by
      rw [hfpN, hfmN]; omega
    have hfmN1 : 1 ≤ knFm C (knNegCell x) := by rw [hfmN]; omega
    have hLN := knLab_large_neg C hn hk h2 hneN' hlargeN hnegN hfmN1
    rw [hLx, hLN]
    unfold knLabLargeNeg knLabLargePos knNegLabel
    dsimp only
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [Fin.mk.injEq, hfmN]
  · have hlarge : ¬ (knFp C x = 0 ∧ knFm C x = 0) := by intro hcon; omega
    have hfm1 : 1 ≤ knFm C x := by omega
    have hLx := knLab_large_neg C hn hk h2 hne hlarge (by omega) hfm1
    have hlargeN : ¬ (knFp C (knNegCell x) = 0 ∧
        knFm C (knNegCell x) = 0) := by
      rw [hfpN, hfmN]; intro hcon; omega
    have hposN : knFm C (knNegCell x) < knFp C (knNegCell x) := by
      rw [hfpN, hfmN]; omega
    have hfpN1 : 1 ≤ knFp C (knNegCell x) := by rw [hfpN]; omega
    have hLN := knLab_large_pos C hn hk h2 hneN' hlargeN hposN hfpN1
    rw [hLx, hLN]
    unfold knLabLargeNeg knLabLargePos knNegLabel
    dsimp only
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [Fin.mk.injEq, hfpN]


private theorem knNotColorable {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n) :
    ¬ (kneserGraph n k).Colorable (n - 2 * k + 1) := by
  intro hC
  obtain ⟨C⟩ := hC
  have hn : 0 < n := by omega
  obtain ⟨x, y, hconsX, hconsY, hsub, heq⟩ :=
    knTucker (knLab C hn hk h2) (knLab_antipodal C hn hk h2)
  exact knLab_noCompl C hn hk h2 x y hconsX hconsY hsub heq

/--
**Kneser–Lovász theorem.** Let $n$ and $k$ be natural numbers with $0 < k$ and $2k \le n$. The
Kneser graph $K(n, k)$, whose vertices are the $k$-element subsets of $\{0, 1, \dots, n-1\}$ and
in which two such subsets are adjacent when they are disjoint and distinct, has chromatic number
$n - 2k + 2$.

Proves `Wanted` entry `kneser_lovasz`.

Source: L. Lovasz, JCT A 25 (1978), 319-324, DOI 10.1016/0097-3165(78)90022-5.
-/
public theorem kneser_lovasz {n k : ℕ} (hk : 0 < k) (h : 2 * k ≤ n) :
    (kneserGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ∞) := by
  have hcast : (n - 2 * k + 2 : ℕ∞) =
      (((n - 2 * k + 1 : ℕ) : ℕ∞) + 1) := by
    have e1 : ((2 * k : ℕ) : ℕ∞) = 2 * (↑k : ℕ∞) := by push_cast; ring
    have e2 : ((n - 2 * k : ℕ) : ℕ∞) =
        (↑n : ℕ∞) - ((2 * k : ℕ) : ℕ∞) :=
      ENat.natCast_sub n (2 * k)
    have e4 : ((n - 2 * k + 1 : ℕ) : ℕ∞) =
        ((n - 2 * k : ℕ) : ℕ∞) + 1 := by
      push_cast
      ring
    rw [← e1, ← e2, e4]
    ring
  rw [hcast, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨knUpperColoring hk h, knNotColorable hk h⟩

end MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted
