/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# Every 2-overlap grove is a grove

Let `S` be a 2-overlap grove and let `d` be one of at least two taxa in the union of its members.
Then some compatible assignment of trees to the members of `S` forces `d` apart: every supertree
has a cluster containing all taxa except `d`. This assignment resolves each triple of taxa that
contains `d`, with `d` as outgroup. Every cross triple of a partition of `S` is therefore resolved
by some compatible assignment, and `S` is a grove.

The assignment is recorded by a family `F` of pairwise nested or disjoint clusters: any binary
hierarchy containing `F` induces trees on the members of `S`. For a single taxon set `X` the
cluster of all taxa in `X` except `d` suffices. Now suppose that such families exist for `S`, whose
members have union `L`, and let `X` be a further taxon set sharing two taxa `a` and `b` with a
member of `S`.

* If `d ∈ L`, assume `a ≠ d` by exchanging `a` and `b` if necessary. In the family for `d`, place
  the taxa in `X \ L` next to `a`. In every supertree some cluster `C` contains all of `L` except
  `d`, and some cluster `D` meets `X` in `a` and the taxa in `X \ L`. They share `a`, so they are
  nested, and the larger one contains all taxa except `d`.
* If `d ∉ L`, add the cluster of all taxa except `d` to the family for `b`. In every supertree some
  cluster `C` contains all of `L` except `b`, and some cluster `D` contains all of `X` except `d`.
  They share `a`, and `b` lies in `D` only, so `D` contains `C` and hence all taxa except `d`.

A largest subfamily of a 2-overlap grove for which such families exist is the whole grove, since
otherwise connectivity gives a further member sharing two taxa with a member of the subfamily.

## Main results

* `Domains.Biology.Phylogenetics.Groves.isGrove_of_isTwoOverlapGrove`: a finite family of taxon
  sets whose 2-overlap graph is connected is a grove.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Theorem 3.16 and Corollary 3.17)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

open Cslib.Bioinformatics.Phylogenetics.Splits

variable {α : Type*} [DecidableEq α]

/-- Any two members of the family are nested or disjoint. -/
private def IsLaminar (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

/-- On each member of `S`, every nonempty restriction of a cluster in `F` is also the restriction
of a cluster in `H`. -/
private def Realizes (S F H : Finset (Finset α)) : Prop :=
  ∀ X ∈ S, ∀ C ∈ F, (C ∩ X).Nonempty → ∃ D ∈ H, D ∩ X = C ∩ X

/-- Some family `F` of pairwise nested or disjoint nonempty clusters on the taxa of `S` forces the
taxon `d` apart: every family of pairwise nested or disjoint clusters that realizes the
restrictions of `F` to the members of `S` has a cluster without `d` that contains all other taxa
of `S`. -/
private def Separates (S : Finset (Finset α)) (d : α) : Prop :=
  ∃ F : Finset (Finset α), (∀ C ∈ F, C.Nonempty ∧ C ⊆ S.biUnion id) ∧ IsLaminar F ∧
    ∀ H, IsLaminar H → Realizes S F H → ∃ C ∈ H, d ∉ C ∧ (S.biUnion id).erase d ⊆ C

omit [DecidableEq α] in
/-- In a laminar family, a cluster `C` is contained in any cluster `D` that shares a taxon with
`C` and contains a taxon outside `C`. -/
private lemma IsLaminar.subset {H : Finset (Finset α)} (hH : IsLaminar H) {C D : Finset α}
    (hC : C ∈ H) (hD : D ∈ H) {a b : α} (haC : a ∈ C) (haD : a ∈ D) (hbC : b ∉ C) (hbD : b ∈ D) :
    C ⊆ D := by
  rcases hH C hC D hD with h | h | h
  · exact h
  · exact absurd (h hbD) hbC
  · exact absurd haD (Finset.disjoint_left.mp h haC)

/-- A family consisting of one taxon set with at least two taxa separates each of its taxa. -/
private lemma separates_singleton {X : Finset α} {d : α} (hd : d ∈ X) (h : (X.erase d).Nonempty) :
    Separates {X} d := by
  have hX : X.erase d ∩ X = X.erase d := Finset.inter_eq_left.mpr (Finset.erase_subset d X)
  refine ⟨{X.erase d}, ?_, ?_, fun H _ hr => ?_⟩
  · simpa [Finset.erase_subset] using h
  · intro C hC D hD
    rw [Finset.mem_singleton.mp hC, Finset.mem_singleton.mp hD]
    exact .inl subset_rfl
  · obtain ⟨C, hC, hCX⟩ := hr X (Finset.mem_singleton_self X) (X.erase d)
      (Finset.mem_singleton_self _) (hX.symm ▸ h)
    rw [hX] at hCX
    rw [Finset.singleton_biUnion, id_eq]
    refine ⟨C, hC, fun hdC => ?_, hCX ▸ Finset.inter_subset_left⟩
    exact Finset.notMem_erase d X (hCX ▸ Finset.mem_inter.mpr ⟨hdC, hd⟩)

/-- If `S` separates `b`, and `X` shares two taxa `a` and `b` with `S`, then `insert X S` separates
every taxon `d` in `X` that is new to `S`. -/
private lemma separates_insert_of_notMem {S : Finset (Finset α)} {X : Finset α} {a b d : α}
    (hab : a ≠ b) (haX : a ∈ X) (hbX : b ∈ X) (haS : a ∈ S.biUnion id) (hbS : b ∈ S.biUnion id)
    (hS : Separates S b) (hdX : d ∈ X) (hdS : d ∉ S.biUnion id) : Separates (insert X S) d := by
  obtain ⟨F, hF, hlam, hforce⟩ := hS
  have hda : a ≠ d := fun h => hdS (h ▸ haS)
  have hdb : b ≠ d := fun h => hdS (h ▸ hbS)
  rw [Separates, Finset.biUnion_insert, id_eq]
  generalize S.biUnion id = L at *
  have hFL : ∀ C ∈ F, C ⊆ (X ∪ L).erase d := fun C hC x hx => Finset.mem_erase.mpr
    ⟨fun h => hdS (h ▸ (hF C hC).2 hx), Finset.mem_union_right X ((hF C hC).2 hx)⟩
  refine ⟨insert ((X ∪ L).erase d) F, ?_, ?_, fun H hH hr => ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact ⟨⟨a, by simp [hda, haX]⟩, Finset.erase_subset _ _⟩
    · exact ⟨(hF C hC).1, (hF C hC).2.trans Finset.subset_union_right⟩
  · intro C hC D hD
    rcases Finset.mem_insert.mp hC with rfl | hC <;> rcases Finset.mem_insert.mp hD with rfl | hD
    · exact .inl subset_rfl
    · exact .inr (.inl (hFL D hD))
    · exact .inl (hFL C hC)
    · exact hlam C hC D hD
  · obtain ⟨C, hC, hbC, hLC⟩ := hforce H hH fun Y hY C hC =>
      hr Y (Finset.mem_insert_of_mem hY) C (Finset.mem_insert_of_mem hC)
    obtain ⟨D, hD, hDX⟩ := hr X (Finset.mem_insert_self X S) _ (Finset.mem_insert_self _ F)
      ⟨a, by simp [hda, haX]⟩
    have hmem (x : α) (hx : x ∈ X) : x ∈ D ↔ x ≠ d := by
      simpa [hx] using Finset.ext_iff.mp hDX x
    have hCD : C ⊆ D := hH.subset hC hD (hLC (Finset.mem_erase.mpr ⟨hab, haS⟩))
      ((hmem a haX).mpr hda) hbC ((hmem b hbX).mpr hdb)
    refine ⟨D, hD, fun h => (hmem d hdX).mp h rfl, fun x hx => ?_⟩
    obtain ⟨hxd, hx⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hmem x hx).mpr hxd
    · by_cases hxb : x = b
      · exact hxb ▸ (hmem b hbX).mpr hdb
      · exact hCD (hLC (Finset.mem_erase.mpr ⟨hxb, hx⟩))

/-- Adding a taxon set `X` that shares two taxa `a ≠ d` and `b` with `S` preserves the separation
of a taxon `d` of `S`: the taxa in `X` that are new to `S` are placed next to `a`. -/
private lemma separates_insert_of_mem {S : Finset (Finset α)} {X : Finset α} {a b d : α}
    (hab : a ≠ b) (haX : a ∈ X) (hbX : b ∈ X) (haS : a ∈ S.biUnion id) (hbS : b ∈ S.biUnion id)
    (hda : a ≠ d) (hdS : d ∈ S.biUnion id) (hS : Separates S d) : Separates (insert X S) d := by
  obtain ⟨F, hF, hlam, hforce⟩ := hS
  have hSL : ∀ Y ∈ S, Y ⊆ S.biUnion id := fun Y hY => Finset.subset_biUnion_of_mem id hY
  rw [Separates, Finset.biUnion_insert, id_eq]
  generalize S.biUnion id = L at *
  let N : Finset α := insert a (X \ L)
  let lift (C : Finset α) : Finset α := if a ∈ C then C ∪ X \ L else C
  have hlift (C : Finset α) (x : α) : x ∈ lift C ↔ x ∈ C ∨ a ∈ C ∧ x ∈ X ∧ x ∉ L := by
    by_cases h : a ∈ C <;> simp [lift, h]
  have hN (x : α) : x ∈ N ↔ x = a ∨ x ∈ X ∧ x ∉ L := by simp [N]
  have hsub : ∀ C ∈ F, C ⊆ L := fun C hC => (hF C hC).2
  have hNlift (C : Finset α) (hC : C ∈ F) : N ⊆ lift C ∨ Disjoint N (lift C) := by
    by_cases haC : a ∈ C
    · refine .inl fun x hx => (hlift C x).mpr ?_
      rcases (hN x).mp hx with rfl | hx
      exacts [.inl haC, .inr ⟨haC, hx⟩]
    · refine .inr (Finset.disjoint_left.mpr fun x hx hxC => ?_)
      have hxC := ((hlift C x).mp hxC).resolve_right fun h => haC h.1
      rcases (hN x).mp hx with rfl | hx
      exacts [haC ‹_›, hx.2 (hsub C hC ‹_›)]
  have hliftlam (C : Finset α) (hC : C ∈ F) (D : Finset α) (hD : D ∈ F) :
      lift C ⊆ lift D ∨ lift D ⊆ lift C ∨ Disjoint (lift C) (lift D) := by
    have hmono {C D : Finset α} (h : C ⊆ D) : lift C ⊆ lift D := fun x hx =>
      (hlift D x).mpr (((hlift C x).mp hx).imp (fun hx => h hx) fun hx => ⟨h hx.1, hx.2⟩)
    refine (hlam C hC D hD).imp hmono (Or.imp hmono fun h => ?_)
    rw [Finset.disjoint_left] at h ⊢
    intro x hxC hxD
    rcases (hlift C x).mp hxC with hxC | hxC <;> rcases (hlift D x).mp hxD with hxD | hxD
    exacts [h hxC hxD, hxD.2.2 (hsub C hC hxC), hxC.2.2 (hsub D hD hxD), h hxC.1 hxD.1]
  refine ⟨insert N (F.image lift), ?_, ?_, fun H hH hr => ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · refine ⟨⟨a, by simp [hN]⟩, fun x hx => ?_⟩
      rcases (hN x).mp hx with rfl | hx
      · exact Finset.mem_union_left L haX
      · exact Finset.mem_union_left L hx.1
    · obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨x, hx⟩ := (hF C hCF).1
      refine ⟨⟨x, (hlift C x).mpr (.inl hx)⟩, fun x hx => ?_⟩
      rcases (hlift C x).mp hx with hx | hx
      · exact Finset.mem_union_right X (hsub C hCF hx)
      · exact Finset.mem_union_left L hx.2.1
  · intro C hC D hD
    rcases Finset.mem_insert.mp hC with rfl | hC <;> rcases Finset.mem_insert.mp hD with rfl | hD
    · exact .inl subset_rfl
    · obtain ⟨D, hDF, rfl⟩ := Finset.mem_image.mp hD
      exact (hNlift D hDF).imp_right .inr
    · obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hC
      exact .inr ((hNlift C hCF).imp_right (·.symm))
    · obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨D, hDF, rfl⟩ := Finset.mem_image.mp hD
      exact hliftlam C hCF D hDF
  · obtain ⟨C, hC, hdC, hLC⟩ := hforce H hH fun Y hY C hC hne => by
      have h : lift C ∩ Y = C ∩ Y := by
        ext x
        simp only [Finset.mem_inter, hlift]
        exact ⟨fun h => ⟨h.1.resolve_right fun h' => h'.2.2 (hSL Y hY h.2), h.2⟩,
          fun h => ⟨.inl h.1, h.2⟩⟩
      rw [← h] at hne ⊢
      exact hr Y (Finset.mem_insert_of_mem hY) _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hC)) hne
    obtain ⟨D, hD, hDX⟩ := hr X (Finset.mem_insert_self X S) N (Finset.mem_insert_self _ _)
      ⟨a, by simp [hN, haX]⟩
    have hmem (x : α) (hx : x ∈ X) : x ∈ D ↔ x = a ∨ x ∉ L := by
      simpa [hx, hN] using Finset.ext_iff.mp hDX x
    have haC : a ∈ C := hLC (Finset.mem_erase.mpr ⟨hda, haS⟩)
    have haD : a ∈ D := (hmem a haX).mpr (.inl rfl)
    have hbD : b ∉ D := fun h => ((hmem b hbX).mp h).elim (fun h => hab h.symm) (· hbS)
    -- The cluster `D` can contain `d` only if `X` does not, and then `b` lies in `C`.
    have hCD : D ⊆ C ∨ C ⊆ D ∧ d ∉ D := by
      rcases hH D hD C hC with h | h | h
      · exact .inl h
      · refine .inr ⟨h, fun hdD => ?_⟩
        by_cases hdX : d ∈ X
        · exact ((hmem d hdX).mp hdD).elim (fun h => hda h.symm) (· hdS)
        · exact hbD (h (hLC (Finset.mem_erase.mpr ⟨fun h => hdX (h ▸ hbX), hbS⟩)))
      · exact absurd haC (Finset.disjoint_left.mp h haD)
    have hX (x : α) (hx : x ∈ X) (hxL : x ∉ L) : x ∈ D := (hmem x hx).mpr (.inr hxL)
    rcases hCD with h | ⟨h, hdD⟩
    · refine ⟨C, hC, hdC, fun x hx => ?_⟩
      obtain ⟨hxd, hx⟩ := Finset.mem_erase.mp hx
      by_cases hxL : x ∈ L
      · exact hLC (Finset.mem_erase.mpr ⟨hxd, hxL⟩)
      · exact h (hX x ((Finset.mem_union.mp hx).resolve_right hxL) hxL)
    · refine ⟨D, hD, hdD, fun x hx => ?_⟩
      obtain ⟨hxd, hx⟩ := Finset.mem_erase.mp hx
      by_cases hxL : x ∈ L
      · exact h (hLC (Finset.mem_erase.mpr ⟨hxd, hxL⟩))
      · exact hX x ((Finset.mem_union.mp hx).resolve_right hxL) hxL

/-- If `X` shares at least two taxa with a member of `S`, and `S` separates each of its taxa
unless there is only one, then `insert X S` separates each of its taxa. -/
private lemma separates_insert {S : Finset (Finset α)} {X Y : Finset α} (hY : Y ∈ S)
    (hXY : 2 ≤ (Y ∩ X).card)
    (hS : ∀ d ∈ S.biUnion id, ((S.biUnion id).erase d).Nonempty → Separates S d) :
    ∀ d ∈ (insert X S).biUnion id, Separates (insert X S) d := by
  intro d hd
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hXY
  obtain ⟨haY, haX⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbY, hbX⟩ := Finset.mem_inter.mp hb
  have haS : a ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨Y, hY, haY⟩
  have hbS : b ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨Y, hY, hbY⟩
  by_cases hdS : d ∈ S.biUnion id
  · by_cases hda : a = d
    · have hdb : b ≠ d := hda ▸ hab.symm
      exact separates_insert_of_mem hab.symm hbX haX hbS haS hdb hdS
        (hS d hdS ⟨b, Finset.mem_erase.mpr ⟨hdb, hbS⟩⟩)
    · exact separates_insert_of_mem hab haX hbX haS hbS hda hdS
        (hS d hdS ⟨a, Finset.mem_erase.mpr ⟨hda, haS⟩⟩)
  · rw [Finset.biUnion_insert, Finset.mem_union] at hd
    exact separates_insert_of_notMem hab haX hbX haS hbS
      (hS b hbS ⟨a, Finset.mem_erase.mpr ⟨hab, haS⟩⟩) (hd.resolve_right hdS) hdS

/-- A 2-overlap grove separates each of its taxa unless there is only one. -/
private lemma separates_of_isTwoOverlapGrove {S : Finset (Finset α)} (hS : IsTwoOverlapGrove S)
    {d : α} (hd : d ∈ S.biUnion id) (h : ((S.biUnion id).erase d).Nonempty) : Separates S d := by
  classical
  have hconn := isTwoOverlapGrove_iff.mp hS
  obtain ⟨X₀⟩ := hconn.nonempty
  let P (A : Finset (Finset α)) : Prop := A.Nonempty ∧
    ∀ d ∈ A.biUnion id, ((A.biUnion id).erase d).Nonempty → Separates A d
  have hP₀ : P {X₀.val} := by
    refine ⟨Finset.singleton_nonempty _, fun d hd h => ?_⟩
    rw [Finset.singleton_biUnion, id_eq] at hd h
    exact separates_singleton hd h
  -- A largest subfamily for which the claim holds is `S`, since `S` is connected.
  obtain ⟨A, hA, hmax⟩ := {A ∈ S.powerset | P A}.exists_max_image Finset.card
    ⟨{X₀.val}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr X₀.2), hP₀⟩⟩
  obtain ⟨hAS, ⟨Y, hY⟩, hsep⟩ := Finset.mem_filter.mp hA
  rw [Finset.mem_powerset] at hAS
  suffices S ⊆ A by
    obtain rfl := hAS.antisymm this
    exact hsep d hd h
  intro X hX
  by_contra hXA
  obtain ⟨p⟩ := hconn.preconnected ⟨Y, hAS hY⟩ ⟨X, hX⟩
  obtain ⟨e, -, he₁, he₂⟩ := p.exists_boundary_dart {Z : S | Z.val ∈ A} hY hXA
  have hcard := hmax (insert e.snd.val A) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset e.snd.2 hAS), Finset.insert_nonempty _ _,
      fun d hd _ => separates_insert he₁ (twoOverlapGraph_adj.mp e.adj).2 hsep d hd⟩)
  rw [Finset.card_insert_of_notMem he₂] at hcard
  exact Nat.not_succ_le_self _ hcard

/-- Connectivity of the graph joining distinct taxon sets with at least two common taxa
suffices for the family to be a grove.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.16 and Corollary 3.17)][fischer2011groves] (not read; unverified). -/
public theorem isGrove_of_isTwoOverlapGrove {S : Finset (Finset α)}
    (hS : IsTwoOverlapGrove S) : IsGrove S := by
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨hcard, hTS, -⟩ := isCrossTriple_iff.mp hT
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hx : x ∈ S.biUnion id := hTS (by simp)
  have hy : y ∈ S.biUnion id := hTS (by simp)
  have hz : z ∈ S.biUnion id := hTS (by simp)
  obtain ⟨F, hF, hlam, hforce⟩ := separates_of_isTwoOverlapGrove hS hz
    ⟨x, Finset.mem_erase.mpr ⟨hxz, hx⟩⟩
  obtain ⟨H, hH, hFH⟩ := exists_isBinaryHierarchy_superset ⟨x, hx⟩ hF hlam
  refine ⟨⟨fun X => (H.image (· ∩ X.val)).erase ∅, H, isSupertree_iff.mpr ⟨hH, fun _ => rfl⟩⟩,
    isInformativeFor_iff.mpr ⟨⟨x, y, z⟩, hT, fun K hK => ?_⟩⟩
  obtain ⟨hK, hKH⟩ := isSupertree_iff.mp hK
  -- Every supertree of the assignment has the restrictions of the clusters in `F`.
  obtain ⟨C, hC, hzC, hCS⟩ := hforce K hK.2.2.2.1 fun X hX C hC hne => by
    have h : C ∩ X ∈ (K.image (· ∩ X)).erase ∅ := by
      rw [hKH ⟨X, hX⟩]
      exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_image_of_mem _ (hFH hC)⟩
    exact Finset.mem_image.mp (Finset.mem_of_mem_erase h)
  exact ⟨C, hC, hCS (Finset.mem_erase.mpr ⟨hxz, hx⟩), hCS (Finset.mem_erase.mpr ⟨hyz, hy⟩), hzC⟩

end Domains.Biology.Phylogenetics.Groves
