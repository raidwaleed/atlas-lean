/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
import Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

/-!
# The corrected two-colour characterization of best match graphs

A leaf-coloured rooted tree defines a best match graph on its leaves. This module proves that a
connected coloured digraph is a best match graph exactly when each of its two-colour induced
digraphs is one, the triples displayed by their least resolved trees are consistent, and the Aho
tree of those triples explains the digraph. Trees are represented by their cluster systems, as in
`Domains.Biology.Phylogenetics.AhoTreeCharacterization`.

## Main definitions

* `WantedExt.Biology.CorrectedTwoColourCharacterizationWanted.twoColourGraph`: the digraph
  induced on the vertices of two colours.
* `WantedExt.Biology.CorrectedTwoColourCharacterizationWanted.PairwiseBestMatchGraphs`: every
  two-colour induced digraph is a best match graph without sinks.
* `WantedExt.Biology.CorrectedTwoColourCharacterizationWanted.pairwiseLeastResolvedTriples`: the
  union of the triples displayed by the least resolved trees of the two-colour induced digraphs.
* `WantedExt.Biology.CorrectedTwoColourCharacterizationWanted.TriplesConsistent`: some tree
  displays every triple of the set.

## Main results

`isBestMatchGraph_iff_twoColour_ahoTree_explains` states the characterization, the uniqueness of
the least resolved tree, the equality of the two Aho trees, and the arc inclusions for consistent
triple sets.

## Proof outline

* BUILD succeeds on every consistent triple set and returns a tree displaying it.
* Adding triples that the Aho tree already displays does not change the Aho tree.
* Restricting a tree to the leaves of two colours restricts its best match graph, and every
  explaining tree contains the clusters of a least resolved one. So the least resolved tree of a
  best match graph displays the pairwise triples, which include the informative triples.
* If all two-colour induced digraphs are free of sinks, then a tree displaying the informative
  triples has no best match outside the digraph.

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, corrected Theorem 9, property (N4), and Propositions 2 and 3,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057, Theorem 9 as corrected,
https://doi.org/10.1007/s00285-019-01332-9.
-/

@[expose] public section

namespace WantedExt.Biology.CorrectedTwoColourCharacterizationWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted
open Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph (restrictToLeaves)

/-- The vertices whose colours are `s` or `t`. -/
abbrev TwoColourVertices {α : Type*} {n : ℕ} (σ : α → Fin n) (s t : Fin n) :=
  {x : α // σ x = s ∨ σ x = t}

/-- The induced digraph on the two selected colours. Its colouring is the restriction of `σ`. -/
def twoColourGraph {α : Type*} {n : ℕ} (G : Digraph α) (σ : α → Fin n)
    (s t : Fin n) : Digraph (TwoColourVertices σ s t) where
  Adj x y := G.Adj x.val y.val

/-- Every induced graph on distinct colours is a best match graph. Sink-freeness (N4)
is included explicitly.
Surjectivity of the ambient colouring ensures that both selected colours occur. -/
def PairwiseBestMatchGraphs {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (G : Digraph α) (σ : α → Fin n) : Prop :=
  ∀ s t : Fin n, s ≠ t →
    (∀ x : TwoColourVertices σ s t, ∃ y : TwoColourVertices σ s t, G.Adj x.val y.val) ∧
    IsBestMatchGraph (twoColourGraph G σ s t) (fun x => σ x.val)

/-- The union of all nondegenerate triples displayed by the least resolved trees of the
two-colour induced best match graphs, transported to the full vertex type. Quantifying over
least resolved explaining trees avoids choosing a tree when no such tree exists. -/
def pairwiseLeastResolvedTriples {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (G : Digraph α) (σ : α → Fin n) : Set (Triplet α) :=
  {r | r.x ≠ r.y ∧ r.x ≠ r.z ∧ r.y ≠ r.z ∧
    ∃ s t : Fin n, s ≠ t ∧
      ∃ H : Finset (Finset (TwoColourVertices σ s t)),
        LeastResolved H (twoColourGraph G σ s t) (fun x => σ x.val) ∧
        ∃ u : Triplet (TwoColourVertices σ s t),
          DisplaysTriplet H u ∧ r = ⟨u.x.val, u.y.val, u.z.val⟩}

/-- A triple set is consistent when some rooted phylogenetic tree on the full leaf set
displays every triple in it. -/
def TriplesConsistent {α : Type*} [Fintype α] [DecidableEq α]
    (R : Set (Triplet α)) : Prop :=
  ∃ H : Finset (Finset α), IsHierarchy Finset.univ H ∧ ∀ r ∈ R, DisplaysTriplet H r

/-! ### Best matches read off the clusters -/

section BestMatches

variable {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}

/- `y` is a best match of `x` when each cluster containing `x` and a leaf of the colour of `y`
contains `y`. -/
private theorem adj_iff_forall_cluster {H : Finset (Finset α)} {σ : α → S} {x y : α} :
    (bestMatchGraph H σ).Adj x y ↔ σ x ≠ σ y ∧
      ∀ y', σ y' = σ y → ∀ C ∈ H, x ∈ C → y' ∈ C → y ∈ C := by
  classical
  refine and_congr_right fun _ => forall₂_congr fun y' _ => ⟨fun h C hC hx hy' => ?_, fun h => ?_⟩
  · have hy : y ∈ lcaCluster H x y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hyD => hyD⟩
    exact (Finset.mem_filter.mp (h hy)).2 C hC hx hy'
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC hx hy' =>
      (Finset.mem_filter.mp hz).2 C hC hx (h C hC hx hy')⟩

-- The best match graph depends only on which leaves share a colour.
private theorem bestMatchGraph_recolour {S' : Type*} (H : Finset (Finset α)) {σ : α → S}
    {τ : α → S'} (h : ∀ x y, τ x = τ y ↔ σ x = σ y) :
    bestMatchGraph H τ = bestMatchGraph H σ := by
  apply Digraph.ext
  funext x y
  exact propext (by simp only [adj_iff_forall_cluster, ne_eq, h])

private theorem displays_of_informative {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hG : bestMatchGraph H σ = G) {t : Triplet α} (ht : t ∈ informativeTriples G σ) :
    DisplaysTriplet H t := by
  subst hG
  obtain ⟨-, -, -, hxy, hyz, harc, hmiss⟩ := ht
  rw [adj_iff_forall_cluster] at harc hmiss
  by_contra hn
  refine hmiss ⟨fun e => hxy (e.trans hyz.symm), fun y' hy' C hC hx hy'C => ?_⟩
  by_contra hz
  exact hn ⟨C, hC, hx, harc.2 y' (hy'.trans hyz.symm) C hC hx hy'C, hz⟩

-- A leaf has a best match of every other colour that occurs.
private theorem exists_arc_of_colour {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    (σ : α → S) {x y : α} (hxy : σ x ≠ σ y) :
    ∃ z, σ z = σ y ∧ (bestMatchGraph H σ).Adj x z := by
  classical
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
    (H.filter fun C => x ∈ C ∧ ∃ z ∈ C, σ z = σ y) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨hH.1, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hCH, hxC, z, hzC, hz⟩ := Finset.mem_filter.mp hC
  refine ⟨z, hz, adj_iff_forall_cluster.mpr
    ⟨fun e => hxy (e.trans hz), fun w hw D hD hxD hwD => ?_⟩⟩
  rcases hH.2.2.2 C hCH D hD with h | h | h
  · exact h hzC
  · have hDC : D = C := Finset.eq_of_subset_of_card_le h
      (hmin D (Finset.mem_filter.mpr ⟨hD, hxD, w, hwD, hw.trans hz⟩))
    exact hDC ▸ hzC
  · exact absurd hxD (Finset.disjoint_left.mp h hxC)

-- Contracting edges of an explaining tree as long as possible gives a least resolved tree.
private theorem exists_leastResolved_subset {H₀ : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (h₀ : Explains H₀ G σ) : ∃ H ⊆ H₀, LeastResolved H G σ := by
  classical
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image
    (H₀.powerset.filter fun H => Explains H G σ) Finset.card
    ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h₀⟩⟩
  obtain ⟨hpow, hex⟩ := Finset.mem_filter.mp hH
  have hsub := Finset.mem_powerset.mp hpow
  refine ⟨H, hsub, hex, fun C hC hcard hroot heq => ?_⟩
  obtain ⟨⟨huniv, hne, hsingle, hlam⟩, -⟩ := hex
  have herase : IsHierarchy Finset.univ (H.erase C) := by
    refine ⟨Finset.mem_erase.mpr ⟨hroot.symm, huniv⟩,
      fun D hD => hne D (Finset.mem_of_mem_erase hD),
      fun x hx => Finset.mem_erase.mpr ⟨?_, hsingle x hx⟩,
      fun D hD E hE => hlam D (Finset.mem_of_mem_erase hD) E (Finset.mem_of_mem_erase hE)⟩
    rintro rfl
    simp at hcard
  exact (Finset.card_erase_lt_of_mem hC).not_ge (hmin (H.erase C) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), herase, heq⟩))

end BestMatches

/-! ### Restriction to two colours -/

section Restriction

variable {α : Type*} [DecidableEq α]

private theorem mem_restrictToLeaves {H : Finset (Finset α)} {L : Set α}
    [DecidablePred (· ∈ L)] {D : Finset L} :
    D ∈ restrictToLeaves H L ↔ (∃ C ∈ H, C.subtype (· ∈ L) = D) ∧ D.Nonempty := by
  rw [restrictToLeaves, Finset.mem_filter, Finset.mem_image]

variable [Fintype α]

private theorem restrictToLeaves_isHierarchy {H : Finset (Finset α)}
    (hH : IsHierarchy Finset.univ H) (L : Set α) [DecidablePred (· ∈ L)] [Fintype L]
    (hL : L.Nonempty) : IsHierarchy Finset.univ (restrictToLeaves H L) := by
  obtain ⟨a, ha⟩ := hL
  refine ⟨mem_restrictToLeaves.mpr ⟨⟨Finset.univ, hH.1, ?_⟩, ⟨a, ha⟩, Finset.mem_univ _⟩,
    fun D hD => ⟨(mem_restrictToLeaves.mp hD).2, Finset.subset_univ _⟩,
    fun x _ => mem_restrictToLeaves.mpr ⟨⟨{x.val}, hH.2.2.1 _ (Finset.mem_univ _), ?_⟩,
      Finset.singleton_nonempty _⟩, ?_⟩
  · ext z
    simp
  · ext z
    simp [Finset.mem_subtype, Subtype.ext_iff]
  · intro D hD E hE
    obtain ⟨⟨C, hC, rfl⟩, -⟩ := mem_restrictToLeaves.mp hD
    obtain ⟨⟨B, hB, rfl⟩, -⟩ := mem_restrictToLeaves.mp hE
    rcases hH.2.2.2 C hC B hB with h | h | h
    · exact .inl fun z hz => Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hz))
    · exact .inr (.inl fun z hz => Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hz)))
    · exact .inr (.inr (Finset.disjoint_left.mpr fun z hz hz' =>
        Finset.disjoint_left.mp h (Finset.mem_subtype.mp hz) (Finset.mem_subtype.mp hz')))

-- Restricting to a union of colour classes keeps the best matches between its leaves.
private theorem restrictToLeaves_adj {S : Type*} {H : Finset (Finset α)} {σ : α → S} {L : Set α}
    [DecidablePred (· ∈ L)] [Fintype L] {x y : L} (hL : ∀ z, σ z = σ y.val → z ∈ L) :
    (bestMatchGraph (restrictToLeaves H L) fun z : L => σ z.val).Adj x y ↔
      (bestMatchGraph H σ).Adj x.val y.val := by
  rw [adj_iff_forall_cluster, adj_iff_forall_cluster]
  refine and_congr_right fun _ =>
    ⟨fun h z hz C hC hx hzC => ?_, fun h z hz D hD hx hzD => ?_⟩
  · have hxC : x ∈ C.subtype (· ∈ L) := Finset.mem_subtype.mpr hx
    exact Finset.mem_subtype.mp (h ⟨z, hL z hz⟩ hz _
      (mem_restrictToLeaves.mpr ⟨⟨C, hC, rfl⟩, x, hxC⟩) hxC (Finset.mem_subtype.mpr hzC))
  · obtain ⟨⟨C, hC, rfl⟩, -⟩ := mem_restrictToLeaves.mp hD
    exact Finset.mem_subtype.mpr
      (h z.val hz C hC (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hzD))

variable {n : ℕ} {G : Digraph α} {σ : α → Fin n}

-- A tree explaining `G` restricts to a tree explaining the digraph induced on two colours.
private theorem exists_twoColour_explains (hσ : Function.Surjective σ) {H : Finset (Finset α)}
    (hH : Explains H G σ) (s t : Fin n) :
    ∃ K : Finset (Finset (TwoColourVertices σ s t)),
      Explains K (twoColourGraph G σ s t) (fun x => σ x.val) ∧
        ∀ D ∈ K, ∃ C ∈ H, ∀ z : TwoColourVertices σ s t, z ∈ D ↔ z.val ∈ C := by
  obtain ⟨a, ha⟩ := hσ s
  let L : Set α := {x | σ x = s ∨ σ x = t}
  refine ⟨restrictToLeaves H L, ⟨restrictToLeaves_isHierarchy hH.1 L ⟨a, .inl ha⟩, ?_⟩,
    fun D hD => ?_⟩
  · apply Digraph.ext
    funext x y
    refine propext ((restrictToLeaves_adj (L := L) (σ := σ) (H := H) (x := x) (y := y)
      fun z hz => ?_).trans ?_)
    · exact y.2.imp hz.trans hz.trans
    · rw [hH.2]
      rfl
  · obtain ⟨⟨C, hC, rfl⟩, -⟩ := mem_restrictToLeaves.mp hD
    exact ⟨C, hC, fun z => Finset.mem_subtype⟩

-- The least resolved tree of a two-colour best match graph, unique as a cluster system.
private theorem exists_unique_twoColour_leastResolved (hσ : Function.Surjective σ) {s t : Fin n}
    (hst : s ≠ t) {G' : Digraph (TwoColourVertices σ s t)}
    (hG : IsBestMatchGraph G' fun x => σ x.val) :
    ∃ H, LeastResolved H G' (fun x => σ x.val) ∧
      ∀ H', LeastResolved H' G' (fun x => σ x.val) → H' = H := by
  let τ : TwoColourVertices σ s t → Fin 2 := fun x => if σ x.val = s then 0 else 1
  have hτ : ∀ x y, τ x = τ y ↔ σ x.val = σ y.val := by
    intro x y
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;> simp [τ, hx, hy, hst, hst.symm]
  obtain ⟨a, ha⟩ := hσ s
  obtain ⟨b, hb⟩ := hσ t
  have hsurj : Function.Surjective τ := Fin.forall_fin_two.mpr
    ⟨⟨⟨a, .inl ha⟩, by simp [τ, ha]⟩, ⟨⟨b, .inr hb⟩, by simp [τ, hb, hst.symm]⟩⟩
  have hiff : ∀ H, LeastResolved H G' τ ↔ LeastResolved H G' (fun x => σ x.val) := fun H => by
    simp only [LeastResolved, Explains, bestMatchGraph_recolour _ hτ]
  have : Nonempty (TwoColourVertices σ s t) := ⟨⟨a, .inl ha⟩⟩
  obtain ⟨H₀, h₀⟩ := hG
  obtain ⟨H, -, hH, huniq⟩ := (isBestMatchGraph_iff_ahoTree_explains _ 2 G' τ hsurj).2
    ⟨H₀, by simpa only [Explains, bestMatchGraph_recolour _ hτ] using h₀⟩
  exact ⟨H, (hiff H).mp hH, fun H' hH' => huniq H' ((hiff H').mpr hH')⟩

private theorem pairwise_of_isBestMatchGraph (hσ : Function.Surjective σ)
    (hG : IsBestMatchGraph G σ) : PairwiseBestMatchGraphs G σ := by
  obtain ⟨H, hH⟩ := hG
  intro s t hst
  refine ⟨?_, (exists_twoColour_explains hσ hH s t).elim fun K hK => ⟨K, hK.1⟩⟩
  rintro ⟨x, hx⟩
  have hother : ∃ y, σ x ≠ σ y ∧ (σ y = s ∨ σ y = t) := by
    rcases hx with hx | hx
    · obtain ⟨y, hy⟩ := hσ t
      exact ⟨y, fun e => hst (hx.symm.trans (e.trans hy)), .inr hy⟩
    · obtain ⟨y, hy⟩ := hσ s
      exact ⟨y, fun e => hst (hy.symm.trans (e.symm.trans hx)), .inl hy⟩
  obtain ⟨y, hxy, hy⟩ := hother
  obtain ⟨z, hz, harc⟩ := exists_arc_of_colour hH.1 σ hxy
  rw [hH.2] at harc
  exact ⟨⟨z, hy.imp hz.trans hz.trans⟩, harc⟩

private theorem informativeTriples_subset_pairwise (hσ : Function.Surjective σ)
    (hG : PairwiseBestMatchGraphs G σ) :
    informativeTriples G σ ⊆ pairwiseLeastResolvedTriples G σ := by
  rintro r ⟨hxy, hxz, hyz, hcol, htie, harc, hmiss⟩
  obtain ⟨H, hH, -⟩ := exists_unique_twoColour_leastResolved hσ hcol (hG _ _ hcol).2
  refine ⟨hxy, hxz, hyz, σ r.x, σ r.y, hcol, H, hH,
    ⟨⟨r.x, .inl rfl⟩, ⟨r.y, .inr rfl⟩, ⟨r.z, .inr htie.symm⟩⟩,
    displays_of_informative hH.1.2 ?_, rfl⟩
  exact ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
    fun e => hyz (congrArg Subtype.val e), hcol, htie, harc, hmiss⟩

-- Every tree explaining `G` displays the triples of the pairwise least resolved trees.
private theorem displays_of_pairwise (hσ : Function.Surjective σ) {T : Finset (Finset α)}
    (hT : Explains T G σ) {r : Triplet α} (hr : r ∈ pairwiseLeastResolvedTriples G σ) :
    DisplaysTriplet T r := by
  obtain ⟨-, -, -, s, t, hst, H, hH, u, ⟨D, hD, hx, hy, hz⟩, rfl⟩ := hr
  obtain ⟨K, hK, htrace⟩ := exists_twoColour_explains hσ hT s t
  obtain ⟨L, hLK, hL⟩ := exists_leastResolved_subset hK
  obtain ⟨M, -, huniq⟩ := exists_unique_twoColour_leastResolved hσ hst ⟨K, hK⟩
  obtain ⟨C, hC, hDC⟩ := htrace D (hLK ((huniq H hH).trans (huniq L hL).symm ▸ hD))
  exact ⟨C, hC, (hDC _).mp hx, (hDC _).mp hy, fun h => hz ((hDC _).mpr h)⟩

-- Without sinks, a tree displaying the informative triples has no best match outside `G`.
private theorem adj_of_displays_informative (hproper : ∀ x y : α, G.Adj x y → σ x ≠ σ y)
    (hG : PairwiseBestMatchGraphs G σ) {T : Finset (Finset α)}
    (hT : ∀ t ∈ informativeTriples G σ, DisplaysTriplet T t) (x y : α)
    (h : (bestMatchGraph T σ).Adj x y) : G.Adj x y := by
  rw [adj_iff_forall_cluster] at h
  by_contra hmiss
  obtain ⟨⟨z, hz⟩, harc⟩ := (hG (σ x) (σ y) h.1).1 ⟨x, .inl rfl⟩
  have harc : G.Adj x z := harc
  have hzy : σ z = σ y := hz.resolve_left fun e => hproper x z harc e.symm
  obtain ⟨C, hC, hxC, hzC, hyC⟩ := hT ⟨x, z, y⟩ ⟨fun e => hproper x z harc (congrArg σ e),
    fun e => h.1 (congrArg σ e), fun e => hmiss ((show z = y from e) ▸ harc),
    hproper x z harc, hzy, harc, hmiss⟩
  exact hyC (h.2 z hzy C hC hxC hzC)

end Restriction

/-! ### BUILD on a consistent triple set -/

section Build

variable {α : Type*} [DecidableEq α] {R : Set (Triplet α)} {C D : Finset α}

-- A property constant along the triples inside `C` is constant on the components.
private theorem of_reachable {P : α → Prop} {x y : α} (h : (ahoGraph R C).Reachable x y)
    (hP : ∀ t ∈ R, t.x ∈ C → t.y ∈ C → t.z ∈ C → (P t.x ↔ P t.y)) (hx : P x) : P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih =>
    apply ih
    simp only [ahoGraph, SimpleGraph.fromRel_adj, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at hadj
    rcases hadj with ⟨-, ⟨⟨ha, hb⟩, t, ht, rfl, rfl, hz⟩ | ⟨⟨hb, ha⟩, t, ht, rfl, rfl, hz⟩⟩
    · exact (hP t ht ha hb hz).mp hx
    · exact (hP t ht hb ha hz).mpr hx

private theorem reachable_of_triple {t : Triplet α} (ht : t ∈ R) (hx : t.x ∈ C) (hy : t.y ∈ C)
    (hz : t.z ∈ C) : (ahoGraph R C).Reachable t.x t.y := by
  by_cases h : t.x = t.y
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, .inl
      ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), t, ht, rfl, rfl, hz⟩⟩)

private theorem mem_ahoComponents : D ∈ ahoComponents R C ↔
    ∃ x ∈ C, ∀ y, y ∈ D ↔ y ∈ C ∧ (ahoGraph R C).Reachable x y := by
  classical
  simp only [ahoComponents, Finset.mem_image]
  refine exists_congr fun x => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro rfl y
    exact Finset.mem_filter
  · ext y
    rw [Finset.mem_filter, h y]

private theorem exists_component {x : α} (hx : x ∈ C) : ∃ D ∈ ahoComponents R C, x ∈ D := by
  classical
  exact ⟨C.filter fun y => (ahoGraph R C).Reachable x y,
    mem_ahoComponents.mpr ⟨x, hx, fun _ => Finset.mem_filter⟩,
    Finset.mem_filter.mpr ⟨hx, .refl _⟩⟩

private theorem mem_component_iff (hD : D ∈ ahoComponents R C) {u v : α} (hu : u ∈ D) :
    v ∈ D ↔ v ∈ C ∧ (ahoGraph R C).Reachable u v := by
  obtain ⟨x, -, h⟩ := mem_ahoComponents.mp hD
  have hxu := ((h u).mp hu).2
  rw [h v]
  exact and_congr_right fun _ => ⟨hxu.symm.trans, hxu.trans⟩

private theorem component_subset (hD : D ∈ ahoComponents R C) : D ⊆ C := by
  obtain ⟨x, -, h⟩ := mem_ahoComponents.mp hD
  exact fun y hy => ((h y).mp hy).1

private theorem component_eq {D' : Finset α} (hD : D ∈ ahoComponents R C)
    (hD' : D' ∈ ahoComponents R C) {u : α} (hu : u ∈ D) (hu' : u ∈ D') : D = D' :=
  Finset.ext fun _ => (mem_component_iff hD hu).trans (mem_component_iff hD' hu').symm

private theorem build_succ_of_card_le_one (hC : C.card ≤ 1) {k : ℕ} {T : Finset (Finset α)} :
    build (k + 1) R C = some T ↔ C.Nonempty ∧ T = {C} := by
  classical
  by_cases hne : C.Nonempty
  · have h1 : C.card = 1 := le_antisymm hC hne.card_pos
    simp [build, hne, h1, eq_comm]
  · simp [build, hne]

private theorem build_succ_of_one_lt_card (hC : 1 < C.card) {k : ℕ} {T : Finset (Finset α)} :
    build (k + 1) R C = some T ↔ 1 < (ahoComponents R C).card ∧
      ∃ f : Finset α → Finset (Finset α),
        (∀ D ∈ ahoComponents R C, build k R D = some (f D)) ∧
          T = insert C ((ahoComponents R C).biUnion f) := by
  classical
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : C.card ≠ 1 := by omega
  simp only [build, ite_eq_left hne, ite_eq_right h1]
  constructor
  · intro h
    split_ifs at h with hc
    refine ⟨hc.1, fun D => (build k R D).getD ∅, fun D hD => ?_, (Option.some.inj h).symm⟩
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hc.2 D hD)
    simp [hK]
  · rintro ⟨hcard, f, hf, rfl⟩
    rw [ite_eq_left ⟨hcard, fun D hD => by rw [hf D hD]; rfl⟩]
    congr 2
    exact Finset.biUnion_congr rfl fun D hD => by rw [hf D hD]; rfl

private theorem build_subset (k : ℕ) {T : Finset (Finset α)} (h : build k R C = some T) :
    ∀ E ∈ T, E ⊆ C := by
  induction k generalizing C T with
  | zero => simp [build] at h
  | succ k ih =>
    intro E hE
    rcases le_or_gt C.card 1 with hC | hC
    · obtain ⟨-, rfl⟩ := (build_succ_of_card_le_one hC).mp h
      exact (Finset.mem_singleton.mp hE).subset
    · obtain ⟨-, f, hf, rfl⟩ := (build_succ_of_one_lt_card hC).mp h
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact Finset.Subset.refl _
      · obtain ⟨D, hD, hED⟩ := Finset.mem_biUnion.mp hE
        exact (ih (hf D hD) E hED).trans (component_subset hD)

-- BUILD returns the same tree after adding triples which that tree displays.
private theorem build_eq_of_displays {R' : Set (Triplet α)} (hR : R ⊆ R') (k : ℕ)
    {T : Finset (Finset α)} (h : build k R C = some T)
    (hT : ∀ t ∈ R', t.x ∈ C → t.y ∈ C → t.z ∈ C → DisplaysTriplet T t) :
    build k R' C = some T := by
  induction k generalizing C T with
  | zero => simp [build] at h
  | succ k ih =>
    rcases le_or_gt C.card 1 with hC | hC
    · exact (build_succ_of_card_le_one hC).mpr ((build_succ_of_card_le_one hC).mp h)
    obtain ⟨hcard, f, hf, rfl⟩ := (build_succ_of_one_lt_card hC).mp h
    have hblock : ∀ t ∈ R', t.x ∈ C → t.y ∈ C → t.z ∈ C →
        ∃ D ∈ ahoComponents R C, t.x ∈ D ∧ t.y ∈ D ∧ DisplaysTriplet (f D) t := by
      intro t ht hx hy hz
      obtain ⟨E, hE, hxE, hyE, hzE⟩ := hT t ht hx hy hz
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact absurd hz hzE
      · obtain ⟨D, hD, hED⟩ := Finset.mem_biUnion.mp hE
        have hsub := build_subset k (hf D hD) E hED
        exact ⟨D, hD, hsub hxE, hsub hyE, E, hED, hxE, hyE, hzE⟩
    have hreach : ∀ x y, (ahoGraph R' C).Reachable x y ↔ (ahoGraph R C).Reachable x y := by
      refine fun x y => ⟨fun hxy => of_reachable hxy (fun t ht hx hy hz => ?_) (.refl x),
        fun hxy => of_reachable hxy (fun t ht hx hy hz => ?_) (.refl x)⟩
      · obtain ⟨D, hD, hxD, hyD, -⟩ := hblock t ht hx hy hz
        have hedge := ((mem_component_iff hD hxD).mp hyD).2
        exact ⟨fun h => h.trans hedge, fun h => h.trans hedge.symm⟩
      · have hedge := reachable_of_triple (hR ht) hx hy hz
        exact ⟨fun h => h.trans hedge, fun h => h.trans hedge.symm⟩
    have hcomp : ahoComponents R' C = ahoComponents R C := by
      ext D
      simp only [mem_ahoComponents, hreach]
    refine (build_succ_of_one_lt_card hC).mpr
      ⟨hcomp.symm ▸ hcard, f, fun D hD => ?_, by rw [hcomp]⟩
    rw [hcomp] at hD
    refine ih (hf D hD) fun t ht hx hy hz => ?_
    have hsub := component_subset hD
    obtain ⟨D', hD', hxD', -, hdisplay⟩ := hblock t ht (hsub hx) (hsub hy) (hsub hz)
    exact component_eq hD hD' hx hxD' ▸ hdisplay

variable [Fintype α]

-- A tree displaying `R` keeps every component of the Aho graph on `C` strictly below `C`.
private theorem component_card_lt {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    (hR : ∀ t ∈ R, DisplaysTriplet H t) (hC : 1 < C.card) (hD : D ∈ ahoComponents R C) :
    D.card < C.card := by
  classical
  obtain ⟨x, hx, hreach⟩ := mem_ahoComponents.mp hD
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (H.filter fun M => x ∈ M ∧ ¬ C ⊆ M) Finset.card
    ⟨{x}, Finset.mem_filter.mpr ⟨hH.2.2.1 x (Finset.mem_univ _), Finset.mem_singleton_self _,
      fun h => absurd (Finset.card_le_card h) (by simpa using hC)⟩⟩
  obtain ⟨hMH, hxM, hCM⟩ := Finset.mem_filter.mp hM
  have hDM : D ⊆ M := by
    intro y hy
    refine of_reachable (P := (· ∈ M)) ((hreach y).mp hy).2 (fun t ht _ _ hz => ?_) hxM
    obtain ⟨E, hE, hxE, hyE, hzE⟩ := hR t ht
    have key : ∀ u v, u ∈ E → v ∈ E → u ∈ M → v ∈ M := by
      intro u v hu hv huM
      rcases hH.2.2.2 E hE M hMH with h | h | h
      · exact h hv
      · have heq : M = E := Finset.eq_of_subset_of_card_le h
          (hmax E (Finset.mem_filter.mpr ⟨hE, h hxM, fun hCE => hzE (hCE hz)⟩))
        exact heq ▸ hv
      · exact absurd huM (Finset.disjoint_left.mp h hu)
    exact ⟨key _ _ hxE hyE, key _ _ hyE hxE⟩
  obtain ⟨z, hzC, hzM⟩ := Finset.not_subset.mp hCM
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (component_subset hD)).mpr
    ⟨z, hzC, fun h => hzM (hDM h)⟩)

private theorem build_of_consistent {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    (hR : ∀ t ∈ R, DisplaysTriplet H t) (k : ℕ) (hne : C.Nonempty) (hk : C.card ≤ k) :
    ∃ T, build k R C = some T ∧ IsHierarchy C T ∧
      ∀ t ∈ R, t.x ∈ C → t.y ∈ C → t.z ∈ C → DisplaysTriplet T t := by
  classical
  induction k generalizing C with
  | zero => exact absurd hne.card_pos (by omega)
  | succ k ih =>
    rcases le_or_gt C.card 1 with hC | hC
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hC hne.card_pos)
      refine ⟨{{a}}, (build_succ_of_card_le_one hC).mpr ⟨hne, rfl⟩, by simp [IsHierarchy],
        fun t ht hx _ hz => ?_⟩
      obtain ⟨E, -, hxE, -, hzE⟩ := hR t ht
      rw [Finset.mem_singleton] at hx hz
      exact absurd (hz.trans hx.symm ▸ hxE) hzE
    have hlt := fun D (hD : D ∈ ahoComponents R C) => component_card_lt hH hR hC hD
    have hDne : ∀ D ∈ ahoComponents R C, D.Nonempty := fun D hD => by
      obtain ⟨x, hx, h⟩ := mem_ahoComponents.mp hD
      exact ⟨x, (h x).mpr ⟨hx, .refl _⟩⟩
    choose! f hbuild hhier hdisplay using fun D hD =>
      ih (hDne D hD) (Nat.le_of_lt_succ ((hlt D hD).trans_le hk))
    have hmem : ∀ D ∈ ahoComponents R C, ∀ E ∈ f D,
        E ∈ insert C ((ahoComponents R C).biUnion f) := fun D hD E hE =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨D, hD, hE⟩)
    have hsub : ∀ E ∈ insert C ((ahoComponents R C).biUnion f), E.Nonempty ∧ E ⊆ C := by
      intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact ⟨hne, Finset.Subset.refl _⟩
      · obtain ⟨D, hD, hED⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨hEne, hEsub⟩ := (hhier D hD).2.1 E hED
        exact ⟨hEne, hEsub.trans (component_subset hD)⟩
    refine ⟨insert C ((ahoComponents R C).biUnion f),
      (build_succ_of_one_lt_card hC).mpr ⟨?_, f, hbuild, rfl⟩,
      ⟨Finset.mem_insert_self _ _, hsub, fun x hx => ?_, fun E hE F hF => ?_⟩,
      fun t ht hx hy hz => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨D, hD, -⟩ := exists_component (R := R) hx
      obtain ⟨z, hzC, hzD⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlt D hD)
      obtain ⟨D', hD', hzD'⟩ := exists_component (R := R) hzC
      exact Finset.one_lt_card.mpr ⟨D, hD, D', hD', fun h => hzD (h ▸ hzD')⟩
    · obtain ⟨D, hD, hxD⟩ := exists_component (R := R) hx
      exact hmem D hD _ ((hhier D hD).2.2.1 x hxD)
    · rcases Finset.mem_insert.mp hE with rfl | hE'
      · exact .inr (.inl (hsub F hF).2)
      rcases Finset.mem_insert.mp hF with rfl | hF'
      · exact .inl (hsub E hE).2
      obtain ⟨D, hD, hED⟩ := Finset.mem_biUnion.mp hE'
      obtain ⟨D', hD', hFD⟩ := Finset.mem_biUnion.mp hF'
      by_cases heq : D = D'
      · subst heq
        exact (hhier D hD).2.2.2 E hED F hFD
      · exact .inr (.inr (Finset.disjoint_left.mpr fun z hzE hzF => heq (component_eq hD hD'
          (((hhier D hD).2.1 E hED).2 hzE) (((hhier D' hD').2.1 F hFD).2 hzF))))
    · obtain ⟨D, hD, hxD⟩ := exists_component (R := R) hx
      have hyD := (mem_component_iff hD hxD).mpr ⟨hy, reachable_of_triple ht hx hy hz⟩
      by_cases hzD : t.z ∈ D
      · obtain ⟨E, hE, h⟩ := hdisplay D hD t ht hxD hyD hzD
        exact ⟨E, hmem D hD E hE, h⟩
      · exact ⟨D, hmem D hD D (hhier D hD).1, hxD, hyD, hzD⟩

private theorem exists_ahoTree_of_consistent [Nonempty α] (hR : TriplesConsistent R) :
    ∃ T, ahoTree R = some T ∧ IsHierarchy Finset.univ T ∧ ∀ t ∈ R, DisplaysTriplet T t := by
  obtain ⟨H, hH, hR⟩ := hR
  obtain ⟨T, hT, hhier, hdisplay⟩ := build_of_consistent hH hR (Fintype.card α)
    Finset.univ_nonempty Finset.card_univ.le
  exact ⟨T, hT, hhier, fun t ht =>
    hdisplay t ht (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)⟩

end Build

/-! ### The characterization -/

-- The statement names the hypotheses `hconnected` and `hproper` without referring to them.
set_option linter.unusedVariables false in
/-- A connected finite nonempty vertex-coloured digraph with exactly `n` used colours is an
`n`-coloured best match graph if and only if every two-colour induced digraph is a two-coloured
best match graph, the union of all triples displayed by their least resolved trees is
consistent, and the Aho tree of that union reconstructs exactly the original digraph.
In that case this Aho tree is the unique least resolved explaining tree, up to root- and
leaf-label-preserving isomorphism, represented here by equality of cluster systems.

For every best match graph, the Aho trees of its informative triples and of its pairwise
least resolved triple union both exist and have the same cluster system. For a properly
coloured digraph whose two-colour induced digraphs are best match graphs, consistency of
either triple set ensures that its Aho tree exists and its best match graph has only arcs
of the original digraph. These supporting conclusions do not require connectedness.

Connectedness means connectedness after forgetting arc orientations. Finiteness, nonemptiness
and surjective colouring make explicit the source's finite leaf-coloured tree setting.
The inherited `ahoTree` runs BUILD on the full vertex set, including leaves absent from the
triples. The pairwise condition explicitly includes sink-freeness (N4).

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, corrected Theorem 9, property (N4), and Propositions 2 and 3,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057, Theorem 9 as corrected,
https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem isBestMatchGraph_iff_twoColour_ahoTree_explains
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (G : Digraph α) (σ : α → Fin n) (hσ : Function.Surjective σ) :
    (∀ hconnected : (SimpleGraph.fromRel G.Adj).Connected,
      (IsBestMatchGraph G σ ↔
        PairwiseBestMatchGraphs G σ ∧
        TriplesConsistent (pairwiseLeastResolvedTriples G σ) ∧
        ∃ H : Finset (Finset α),
          ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧ bestMatchGraph H σ = G) ∧
      (IsBestMatchGraph G σ →
        ∃ H : Finset (Finset α), ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧
          LeastResolved H G σ ∧
          ∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = H)) ∧
    (IsBestMatchGraph G σ →
      ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
        ahoTree (pairwiseLeastResolvedTriples G σ) = some H) ∧
    (∀ hproper : ∀ x y : α, G.Adj x y → σ x ≠ σ y,
      PairwiseBestMatchGraphs G σ → TriplesConsistent (informativeTriples G σ) →
        ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
          ∀ x y : α, (bestMatchGraph H σ).Adj x y → G.Adj x y) ∧
    (∀ hproper : ∀ x y : α, G.Adj x y → σ x ≠ σ y,
      PairwiseBestMatchGraphs G σ → TriplesConsistent (pairwiseLeastResolvedTriples G σ) →
        ∃ H : Finset (Finset α), ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧
          ∀ x y : α, (bestMatchGraph H σ).Adj x y → G.Adj x y) := by
  have core : IsBestMatchGraph G σ → ∃ T : Finset (Finset α),
      ahoTree (informativeTriples G σ) = some T ∧
        ahoTree (pairwiseLeastResolvedTriples G σ) = some T ∧ LeastResolved T G σ ∧
          ∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = T := by
    intro hG
    obtain ⟨T, hT, hleast, huniq⟩ := (isBestMatchGraph_iff_ahoTree_explains α n G σ hσ).2 hG
    have hsub := informativeTriples_subset_pairwise hσ (pairwise_of_isBestMatchGraph hσ hG)
    exact ⟨T, hT, build_eq_of_displays hsub _ hT fun r hr _ _ _ =>
      displays_of_pairwise hσ hleast.1 hr, hleast, huniq⟩
  refine ⟨fun _ => ⟨⟨fun hG => ?_, ?_⟩, fun hG => ?_⟩, fun hG => ?_, fun hproper hG hR => ?_,
    fun hproper hG hR => ?_⟩
  · obtain ⟨T, -, hT, hleast, -⟩ := core hG
    exact ⟨pairwise_of_isBestMatchGraph hσ hG,
      ⟨T, hleast.1.1, fun r hr => displays_of_pairwise hσ hleast.1 hr⟩, T, hT, hleast.1.2⟩
  · rintro ⟨-, hR, H, hH, hHG⟩
    obtain ⟨T, hT, hhier, -⟩ := exists_ahoTree_of_consistent hR
    have heq : T = H := Option.some.inj (hT.symm.trans hH)
    exact ⟨H, heq ▸ hhier, hHG⟩
  · obtain ⟨T, -, hT, hleast, huniq⟩ := core hG
    exact ⟨T, hT, hleast, huniq⟩
  · obtain ⟨T, hT, hT', -, -⟩ := core hG
    exact ⟨T, hT, hT'⟩
  · obtain ⟨T, hT, -, hdisplay⟩ := exists_ahoTree_of_consistent hR
    exact ⟨T, hT, adj_of_displays_informative hproper hG hdisplay⟩
  · obtain ⟨T, hT, -, hdisplay⟩ := exists_ahoTree_of_consistent hR
    exact ⟨T, hT, adj_of_displays_informative hproper hG fun t ht =>
      hdisplay t (informativeTriples_subset_pairwise hσ hG ht)⟩

end WantedExt.Biology.CorrectedTwoColourCharacterizationWanted
