/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# Informative groves are not closed under union

`Domains.Biology.Phylogenetics.Groves.informativeGroveUnion_counterexample` gives two informative
groves of natural-number taxa that share a member and whose union is not an informative grove.

Both families have the form `{{a, b, c}, {b, c, d}, {d}}` with four distinct taxa. The restrictions
of the caterpillar tree `((a, b), c), d` to its members force the triplets `ab|d` and `ac|d` in
every supertree, and every partition of the family with a cross triple has `{a, b, d}` or
`{a, c, d}` as a cross triple.

The negative claims rest on one fact: a family is not a grove if it is the union of two disjoint
nonempty subfamilies whose taxon sets have at most one taxon in common, and three of its taxa lie
together in neither taxon set. For two taxa `u`, `v` of one subfamily and a taxon `w` of the other
subfamily alone, the triplet `uw|v` can be added to all the triplets that a given supertree displays
within either taxon set. The correctness of BUILD,
`Cslib.Bioinformatics.Phylogenetics.Splits.build_spec`, turns this into a supertree of the same
input trees displaying `uw|v`. Exchanging `u` and `v` gives one displaying `vw|u`, so no triplet on
`u`, `v`, `w` is forced. In the union of the two groves, this fact applies to the union itself and
to each of the two groves with one further member, so both groves are maximal there.

## Main results

* `Domains.Biology.Phylogenetics.Groves.informativeGroveUnion_counterexample`: the families
  `{{1,2,3},{2,3,4},{4}}` and `{{4,5,6},{5,6,7},{4}}` are informative groves with a common member,
  their union is not an informative grove, and the partition, union and disjointness properties all
  fail for informative groves.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

variable {α : Type*} [DecidableEq α]

/-! ### Triplets and traces of binary hierarchies -/

/-- Two overlapping clusters of a binary hierarchy are nested. -/
private lemma not_crossing {S : Finset α} {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H)
    {C D : Finset α} (hC : C ∈ H) (hD : D ∈ H) {p q w : α} (hwC : w ∈ C) (hwD : w ∈ D)
    (hpC : p ∈ C) (hpD : p ∉ D) (hqD : q ∈ D) (hqC : q ∉ C) : False := by
  rcases hH.2.2.2.1 C hC D hD with h | h | h
  · exact hpD (h hpC)
  · exact hqC (h hqD)
  · exact Finset.disjoint_left.mp h hwC hwD

/-- A binary hierarchy resolves every triple with two distinct taxa of its leaf set. -/
private lemma displaysTriplet_or {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (z : α) :
    DisplaysTriplet H ⟨x, y, z⟩ ∨ DisplaysTriplet H ⟨x, z, y⟩ ∨ DisplaysTriplet H ⟨y, z, x⟩ := by
  have hne : (H.filter fun C => x ∈ C ∧ y ∈ C).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨hH.1, hx, hy⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hCH, hxC, hyC⟩ := Finset.mem_filter.mp hC
  by_cases hzC : z ∈ C
  swap
  · exact Or.inl ⟨C, hCH, hxC, hyC, hzC⟩
  obtain ⟨D, hD, E, hE, hd, hu⟩ :=
    hH.2.2.2.2 C hCH (Finset.one_lt_card.mpr ⟨x, hxC, y, hyC, hxy⟩)
  have hcard : C.card = D.card + E.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have hDpos := (hH.2.1 D hD).1.card_pos
  have hEpos := (hH.2.1 E hE).1.card_pos
  have hDxy : ¬ (x ∈ D ∧ y ∈ D) := fun h => by
    have := hmin D (Finset.mem_filter.mpr ⟨hD, h⟩)
    omega
  have hExy : ¬ (x ∈ E ∧ y ∈ E) := fun h => by
    have := hmin E (Finset.mem_filter.mpr ⟨hE, h⟩)
    omega
  rw [← hu, Finset.mem_union] at hxC hyC hzC
  rcases hzC with hz | hz
  · by_cases h : x ∈ D
    · exact Or.inr (Or.inl ⟨D, hD, h, hz, fun h' => hDxy ⟨h, h'⟩⟩)
    · have hy' := hyC.resolve_right fun h' => hExy ⟨hxC.resolve_left h, h'⟩
      exact Or.inr (Or.inr ⟨D, hD, hy', hz, h⟩)
  · by_cases h : x ∈ E
    · exact Or.inr (Or.inl ⟨E, hE, h, hz, fun h' => hExy ⟨h, h'⟩⟩)
    · have hy' := hyC.resolve_left fun h' => hDxy ⟨hxC.resolve_right h, h'⟩
      exact Or.inr (Or.inr ⟨E, hE, hy', hz, h⟩)

/-- If every triplet with taxa in `X` displayed by one binary hierarchy is displayed by another,
every nonempty trace on `X` of the first is a trace of the second. -/
private lemma trace_subset {S X : Finset α} {H K : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hK : IsBinaryHierarchy S K)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, DisplaysTriplet H ⟨x, y, z⟩ → DisplaysTriplet K ⟨x, y, z⟩) :
    (H.image (· ∩ X)).erase ∅ ⊆ (K.image (· ∩ X)).erase ∅ := by
  intro A hA
  obtain ⟨hA0, hA⟩ := Finset.mem_erase.mp hA
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
  refine Finset.mem_erase.mpr ⟨hA0, Finset.mem_image.mpr ?_⟩
  -- a least cluster of `K` containing the trace
  have hne : (K.filter (C ∩ X ⊆ ·)).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨hK.1, Finset.inter_subset_left.trans (hH.2.1 C hC).2⟩⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hDK, hCD⟩ := Finset.mem_filter.mp hD
  refine ⟨D, hDK, Finset.Subset.antisymm (fun z hz => ?_)
    (Finset.subset_inter hCD Finset.inter_subset_right)⟩
  obtain ⟨hzD, hzX⟩ := Finset.mem_inter.mp hz
  refine Finset.mem_inter.mpr ⟨by_contra fun hzC => ?_, hzX⟩
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
  have hpz : p ≠ z := fun e => hzC (e ▸ (Finset.mem_inter.mp hp).1)
  obtain ⟨E, hE, F, hF, hd, hu⟩ :=
    hK.2.2.2.2 D hDK (Finset.one_lt_card.mpr ⟨p, hCD hp, z, hzD, hpz⟩)
  have hcard : D.card = E.card + F.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have hEpos := (hK.2.1 E hE).1.card_pos
  have hFpos := (hK.2.1 F hF).1.card_pos
  have hEn : ¬ C ∩ X ⊆ E := fun hs => by
    have := hmin E (Finset.mem_filter.mpr ⟨hE, hs⟩)
    omega
  have hFn : ¬ C ∩ X ⊆ F := fun hs => by
    have := hmin F (Finset.mem_filter.mpr ⟨hF, hs⟩)
    omega
  obtain ⟨v, hv, hvE⟩ := Finset.not_subset.mp hEn
  obtain ⟨u, hu', huF⟩ := Finset.not_subset.mp hFn
  have huE : u ∈ E := (Finset.mem_union.mp (hu ▸ hCD hu')).resolve_right huF
  have hvF : v ∈ F := (Finset.mem_union.mp (hu ▸ hCD hv)).resolve_left hvE
  obtain ⟨huC, huX⟩ := Finset.mem_inter.mp hu'
  obtain ⟨hvC, hvX⟩ := Finset.mem_inter.mp hv
  -- the cluster of `K` displaying `uv|z` crosses the half of `D` containing `z`
  obtain ⟨G, hG, huG, hvG, hzG⟩ := h u huX v hvX z hzX ⟨C, hC, huC, hvC, hzC⟩
  dsimp only at huG hvG hzG
  rcases Finset.mem_union.mp (hu ▸ hzD) with hzE | hzF
  · exact not_crossing hK hG hE huG huE hvG hvE hzE hzG
  · exact not_crossing hK hG hF hvG hvF huG huF hzF hzG

/-- Two binary hierarchies on the same leaf set have equal nonempty traces on `X` if every triplet
with taxa in `X` displayed by the first is displayed by the second. -/
private lemma trace_eq {S X : Finset α} {H K : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hK : IsBinaryHierarchy S K) (hX : X ⊆ S)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, DisplaysTriplet H ⟨x, y, z⟩ → DisplaysTriplet K ⟨x, y, z⟩) :
    (K.image (· ∩ X)).erase ∅ = (H.image (· ∩ X)).erase ∅ := by
  refine Finset.Subset.antisymm (trace_subset hK hH fun x hx y hy z hz hd => ?_)
    (trace_subset hH hK h)
  obtain ⟨C, hC, hxC, hyC, hzC⟩ := hd
  dsimp only at hxC hyC hzC
  by_cases hxy : x = y
  · subst hxy
    exact ⟨{x}, hH.2.2.1 x (hX hx), Finset.mem_singleton_self x, Finset.mem_singleton_self x,
      fun e => hzC (by rwa [show z = x from Finset.mem_singleton.mp e])⟩
  rcases displaysTriplet_or hH (hX hx) (hX hy) hxy z with h' | h' | h'
  · exact h'
  · obtain ⟨D, hD, hxD, hzD, hyD⟩ := h x hx z hz y hy h'
    exact (not_crossing hK hC hD hxC hxD hyC hyD hzD hzC).elim
  · obtain ⟨D, hD, hyD, hzD, hxD⟩ := h y hy z hz x hx h'
    exact (not_crossing hK hC hD hyC hyD hxC hxD hzD hzC).elim

/-! ### A second supertree when the taxon sets share at most one taxon -/

/-- An Aho cut can be taken to contain any prescribed element. -/
private lemma exists_cut_mem {R : Finset (Triplet α)} {A : Finset α}
    (h : HasAhoCut R A) {a : α} (ha : a ∈ A) :
    ∃ K ⊆ A, a ∈ K ∧ (A \ K).Nonempty ∧
      ∀ t ∈ R, t.x ∈ A → t.y ∈ A → t.z ∈ A → (t.x ∈ K ↔ t.y ∈ K) := by
  obtain ⟨K, hKA, hK, hK', hR⟩ := h
  by_cases haK : a ∈ K
  · exact ⟨K, hKA, haK, hK', hR⟩
  refine ⟨A \ K, Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨ha, haK⟩, ?_, fun t ht hx hy hz => ?_⟩
  · rwa [Finset.sdiff_sdiff_eq_self hKA]
  · simp only [Finset.mem_sdiff, hx, hy, true_and, hR t ht hx hy hz]

/-- Let `U` and `V` have at most one common taxon, let `u ≠ v` be in `U` and `w` in `V` but not in
`U`. For each binary hierarchy on `U ∪ V` there is one displaying `uw|v` and all triplets within
`U` or within `V` that the given one displays. -/
private lemma exists_displaysTriplet {U V : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy (U ∪ V) H) (hUV : (U ∩ V).card ≤ 1) {u v w : α} (hu : u ∈ U)
    (hv : v ∈ U) (huv : u ≠ v) (hwV : w ∈ V) (hwU : w ∉ U) :
    ∃ K, IsBinaryHierarchy (U ∪ V) K ∧ DisplaysTriplet K ⟨u, w, v⟩ ∧
      ∀ W : Finset α, W = U ∨ W = V → ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
        DisplaysTriplet H ⟨x, y, z⟩ → DisplaysTriplet K ⟨x, y, z⟩ := by
  classical
  have hone : ∀ {a b : α}, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b := fun ha ha' hb hb' =>
    Finset.card_le_one.mp hUV _ (Finset.mem_inter.mpr ⟨ha, ha'⟩) _ (Finset.mem_inter.mpr ⟨hb, hb'⟩)
  let R : Finset (Triplet α) :=
    (((U ∪ V) ×ˢ (U ∪ V) ×ˢ (U ∪ V)).image fun p => ⟨p.1, p.2.1, p.2.2⟩).filter fun t =>
      ((t.x ∈ U ∧ t.y ∈ U ∧ t.z ∈ U) ∨ (t.x ∈ V ∧ t.y ∈ V ∧ t.z ∈ V)) ∧ DisplaysTriplet H t
  have hR : ∀ t : Triplet α, t ∈ R ↔
      ((t.x ∈ U ∧ t.y ∈ U ∧ t.z ∈ U) ∨ (t.x ∈ V ∧ t.y ∈ V ∧ t.z ∈ V)) ∧ DisplaysTriplet H t := by
    intro t
    refine Finset.mem_filter.trans (and_iff_right_of_imp fun ht => Finset.mem_image.mpr
      ⟨(t.x, t.y, t.z), ?_, rfl⟩)
    simp only [Finset.mem_product, Finset.mem_union]
    tauto
  have hRS : ∀ t ∈ R, t.x ∈ U ∪ V ∧ t.y ∈ U ∪ V ∧ t.z ∈ U ∪ V ∧ (t.z ≠ t.x ∨ t.z ≠ t.y) := by
    intro t ht
    obtain ⟨hmem, C, -, hxC, -, hzC⟩ := (hR t).mp ht
    simp only [Finset.mem_union]
    exact ⟨by tauto, by tauto, by tauto, Or.inl fun e => hzC (e ▸ hxC)⟩
  have hS : (U ∪ V).Nonempty := ⟨u, Finset.mem_union_left _ hu⟩
  have hcut := (build_spec hS R hRS).mp ⟨H, hH, fun t ht => ((hR t).mp ht).2⟩
  obtain ⟨K, hK, hKR⟩ := (build_spec hS (insert ⟨u, w, v⟩ R) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hwV, Finset.mem_union_left _ hv,
        Or.inl huv.symm⟩
    · exact hRS t ht)).mpr (by
    intro A hA hAcard
    -- the added triplet matters only if its three taxa are in `A`
    by_cases hall : u ∈ A ∧ w ∈ A ∧ v ∈ A
    swap
    · obtain ⟨M, hMA, hM, hM', hMR⟩ := hcut A hA hAcard
      refine ⟨M, hMA, hM, hM', fun t ht hx hy hz => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (hall ⟨hx, hy, hz⟩).elim
      · exact hMR t ht hx hy hz
    obtain ⟨huA, hwA, hvA⟩ := hall
    have key : ∀ M ⊆ A, M.Nonempty → (A \ M).Nonempty → (u ∈ M ↔ w ∈ M) →
        (∀ t ∈ R, t.x ∈ A → t.y ∈ A → t.z ∈ A → (t.x ∈ M ↔ t.y ∈ M)) →
        HasAhoCut (insert ⟨u, w, v⟩ R) A := by
      refine fun M hMA hM hM' huw hMR => ⟨M, hMA, hM, hM', fun t ht hx hy hz => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact huw
      · exact hMR t ht hx hy hz
    -- cut the part of `A` in `U`, with `u` in `P`
    obtain ⟨P, hPA, huP, ⟨q, hq⟩, hPR⟩ := exists_cut_mem (hcut (A ∩ U)
      (Finset.inter_subset_left.trans hA) (Finset.one_lt_card.mpr ⟨u, Finset.mem_inter.mpr
        ⟨huA, hu⟩, v, Finset.mem_inter.mpr ⟨hvA, hv⟩, huv⟩)) (Finset.mem_inter.mpr ⟨huA, hu⟩)
    simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_sdiff] at hPA hq hPR
    by_cases hr : ∃ r ∈ A, r ∈ U ∧ r ∈ V ∧ r ∉ P
    swap
    · -- the other side of the cut avoids `V`
      refine key ((A ∩ U) \ P) (Finset.sdiff_subset.trans Finset.inter_subset_left)
        ⟨q, by simpa using hq⟩ ⟨u, by simp [huA, huP]⟩ (by simp [huP, hwU]) fun t ht hx hy hz => ?_
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      rcases ((hR t).mp ht).1 with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · have := hPR t ht ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hz, h₃⟩
        tauto
      · have h₄ : ¬ (t.x ∈ U ∧ t.x ∉ P) := fun h => hr ⟨_, hx, h.1, h₁, h.2⟩
        have h₅ : ¬ (t.y ∈ U ∧ t.y ∉ P) := fun h => hr ⟨_, hy, h.1, h₂, h.2⟩
        tauto
    obtain ⟨r, hrA, hrU, hrV, hrP⟩ := hr
    have hwr : w ≠ r := fun e => hwU (e ▸ hrU)
    -- cut the part of `A` in `V`, with `w` in `Q`
    obtain ⟨Q, hQA, hwQ, ⟨s, hs⟩, hQR⟩ := exists_cut_mem (hcut (A ∩ V)
      (Finset.inter_subset_left.trans hA) (Finset.one_lt_card.mpr ⟨w, Finset.mem_inter.mpr
        ⟨hwA, hwV⟩, r, Finset.mem_inter.mpr ⟨hrA, hrV⟩, hwr⟩)) (Finset.mem_inter.mpr ⟨hwA, hwV⟩)
    simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_sdiff] at hQA hs hQR
    have hPV : ∀ {a}, a ∈ P → a ∉ V := fun ha haV =>
      hrP (hone (hPA ha).2 haV hrU hrV ▸ ha)
    by_cases hrQ : r ∈ Q
    · -- the other side of this cut avoids `U`
      have hUQ : ∀ {a}, a ∈ U → a ∈ V → a ∈ Q := fun haU haV => hone haU haV hrU hrV ▸ hrQ
      refine key ((A ∩ V) \ Q) (Finset.sdiff_subset.trans Finset.inter_subset_left)
        ⟨s, by simpa using hs⟩ ⟨w, by simp [hwA, hwQ]⟩ (by simp [hPV huP, hwQ])
        fun t ht hx hy hz => ?_
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      rcases ((hR t).mp ht).1 with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · have h₄ := hUQ h₁
        have h₅ := hUQ h₂
        tauto
      · have := hQR t ht ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hz, h₃⟩
        tauto
    · -- the two cuts fit together
      have hQU : ∀ {a}, a ∈ Q → a ∉ U := fun ha haU =>
        hrQ (hone haU (hQA ha).2 hrU hrV ▸ ha)
      refine key (P ∪ Q) (Finset.union_subset (fun a ha => (hPA ha).1) fun a ha => (hQA ha).1)
        ⟨u, Finset.mem_union_left _ huP⟩ ⟨r, by simp [hrA, hrP, hrQ]⟩ (by simp [huP, hwQ])
        fun t ht hx hy hz => ?_
      simp only [Finset.mem_union]
      rcases ((hR t).mp ht).1 with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · have := hPR t ht ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hz, h₃⟩
        have h₄ : t.x ∉ Q := fun h => hQU h h₁
        have h₅ : t.y ∉ Q := fun h => hQU h h₂
        tauto
      · have := hQR t ht ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hz, h₃⟩
        have h₄ : t.x ∉ P := fun h => hPV h h₁
        have h₅ : t.y ∉ P := fun h => hPV h h₂
        tauto)
  refine ⟨K, hK, hKR _ (Finset.mem_insert_self _ _), fun W hW x hx y hy z hz hd =>
    hKR _ (Finset.mem_insert_of_mem ((hR _).mpr ⟨?_, hd⟩))⟩
  rcases hW with rfl | rfl
  · exact Or.inl ⟨hx, hy, hz⟩
  · exact Or.inr ⟨hx, hy, hz⟩

/-- A family that is the union of two disjoint nonempty subfamilies whose taxon sets have at most
one common taxon is not a grove if some three of its taxa lie together in neither taxon set. -/
private lemma not_isGrove_union {S₁ S₂ : Finset (Finset α)} (hS : Disjoint S₁ S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (hcap : (S₁.biUnion id ∩ S₂.biUnion id).card ≤ 1)
    {T : Finset α} (hT : T.card = 3) (hTS : T ⊆ S₁.biUnion id ∪ S₂.biUnion id)
    (hT₁ : ¬ T ⊆ S₁.biUnion id) (hT₂ : ¬ T ⊆ S₂.biUnion id) : ¬ IsGrove (S₁ ∪ S₂) := by
  intro hG
  have hU : (S₁ ∪ S₂).biUnion id = S₁.biUnion id ∪ S₂.biUnion id := Finset.union_biUnion
  let π : Finpartition (S₁ ∪ S₂) :=
    (Finpartition.indiscrete h₁.ne_empty).extend h₂.ne_empty hS rfl
  have hπ : ∀ B, B ∈ π.parts ↔ B = S₂ ∨ B = S₁ := by
    intro B
    simp [π]
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp hG π) ⟨T, by
    refine isCrossTriple_iff.mpr ⟨hT, hU ▸ hTS, fun B hB => ?_⟩
    rcases (hπ B).mp hB with rfl | rfl
    · exact hT₂
    · exact hT₁⟩
  obtain ⟨⟨x, y, z⟩, ht, hforced⟩ := isInformativeFor_iff.mp hP
  obtain ⟨H, hH⟩ := P.compatible
  obtain ⟨hHb, hHP⟩ := isSupertree_iff.mp hH
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp ht
  have hn₁ := hcross S₁ ((hπ _).mpr (Or.inr rfl))
  have hn₂ := hcross S₂ ((hπ _).mpr (Or.inl rfl))
  dsimp only at hcard hsub hn₁ hn₂
  rw [hU] at hHb hsub
  have hpair : ∀ p q : α, ¬ ({x, y, z} : Finset α) ⊆ {p, q} := fun p q h => by
    have := (Finset.card_le_card h).trans Finset.card_le_two
    omega
  have hxy : x ≠ y := fun e => hpair y z (by simp [e])
  have hxz : x ≠ z := fun e => hpair y z (by simp [e])
  have hyz : y ≠ z := fun e => hpair x z (by simp [e])
  -- two taxa on one side and the third only on the other side
  have step : ∀ {U V : Finset α}, U = S₁.biUnion id ∧ V = S₂.biUnion id ∨
      U = S₂.biUnion id ∧ V = S₁.biUnion id → ∀ {u v w : α}, u ∈ U → v ∈ U → u ≠ v → w ∈ V →
      w ∉ U → ∃ K, IsBinaryHierarchy (U ∪ V) K ∧ DisplaysTriplet K ⟨u, w, v⟩ ∧
        DisplaysTriplet K ⟨x, y, z⟩ := by
    intro U V hUV u v w hu hv huv hwV hwU
    have hUV' : U ∪ V = S₁.biUnion id ∪ S₂.biUnion id := by
      rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Finset.union_comm _ _
    have hcap' : (U ∩ V).card ≤ 1 := by
      rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcap
      · rwa [Finset.inter_comm]
    obtain ⟨K, hK, hKt, hKH⟩ :=
      exists_displaysTriplet (hUV' ▸ hHb) hcap' hu hv huv hwV hwU
    refine ⟨K, hK, hKt, hforced K (isSupertree_iff.mpr ⟨by rw [hU, ← hUV']; exact hK, fun X => ?_⟩)⟩
    rw [← hHP X]
    have hXU : ∃ W, (W = U ∨ W = V) ∧ X.val ⊆ W := by
      rcases Finset.mem_union.mp X.2 with hX | hX
      · exact ⟨S₁.biUnion id, by tauto, Finset.subset_biUnion_of_mem id hX⟩
      · exact ⟨S₂.biUnion id, by tauto, Finset.subset_biUnion_of_mem id hX⟩
    obtain ⟨W, hW, hXW⟩ := hXU
    refine trace_eq hHb (hUV' ▸ hK) ?_ fun a ha b hb c hc =>
      hKH W hW a (hXW ha) b (hXW hb) c (hXW hc)
    rw [← hU]
    exact Finset.subset_biUnion_of_mem id X.2
  have conflict : ∀ {U V : Finset α}, U = S₁.biUnion id ∧ V = S₂.biUnion id ∨
      U = S₂.biUnion id ∧ V = S₁.biUnion id →
      ¬ (x ∈ U ∧ y ∈ U ∧ z ∈ V ∧ z ∉ U) ∧ ¬ (x ∈ U ∧ z ∈ U ∧ y ∈ V ∧ y ∉ U) ∧
        ¬ (y ∈ U ∧ z ∈ U ∧ x ∈ V ∧ x ∉ U) := by
    intro U V hUV
    refine ⟨fun ⟨hx, hy, hz, hz'⟩ => ?_, fun ⟨hx, hz, hy, hy'⟩ => ?_, fun ⟨hy, hz, hx, hx'⟩ => ?_⟩
    · obtain ⟨K, hK, ⟨C, hC, hxC, hzC, hyC⟩, D, hD, hxD, hyD, hzD⟩ := step hUV hx hy hxy hz hz'
      exact not_crossing hK hC hD hxC hxD hzC hzD hyD hyC
    · obtain ⟨K, hK, ⟨C, hC, hzC, hyC, hxC⟩, D, hD, hxD, hyD, hzD⟩ :=
        step hUV hz hx hxz.symm hy hy'
      exact not_crossing hK hC hD hyC hyD hzC hzD hxD hxC
    · obtain ⟨K, hK, ⟨C, hC, hzC, hxC, hyC⟩, D, hD, hxD, hyD, hzD⟩ :=
        step hUV hz hy hyz.symm hx hx'
      exact not_crossing hK hC hD hxC hxD hzC hzD hyD hyC
  have c₁ := conflict (Or.inl ⟨rfl, rfl⟩)
  have c₂ := conflict (Or.inr ⟨rfl, rfl⟩)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union]
    at hsub hn₁ hn₂
  rcases hsub with ⟨hx | hx, hy | hy, hz | hz⟩
  · exact hn₁ ⟨hx, hy, hz⟩
  · exact c₁.1 ⟨hx, hy, hz, fun h => hn₁ ⟨hx, hy, h⟩⟩
  · exact c₁.2.1 ⟨hx, hz, hy, fun h => hn₁ ⟨hx, h, hz⟩⟩
  · exact c₂.2.2 ⟨hy, hz, hx, fun h => hn₂ ⟨h, hy, hz⟩⟩
  · exact c₁.2.2 ⟨hy, hz, hx, fun h => hn₁ ⟨h, hy, hz⟩⟩
  · exact c₂.2.1 ⟨hx, hz, hy, fun h => hn₂ ⟨hx, h, hz⟩⟩
  · exact c₂.1 ⟨hx, hy, hz, fun h => hn₂ ⟨hx, hy, h⟩⟩
  · exact hn₂ ⟨hx, hy, hz⟩

/-! ### The informative groves -/

/-- The taxa of the family `{{a, b, c}, {b, c, d}, {d}}` are `a`, `b`, `c` and `d`. -/
private lemma biUnion_overlap (a b c d : α) :
    ({{a, b, c}, {b, c, d}, {d}} : Finset (Finset α)).biUnion id = {a, b, c, d} := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id, exists_eq_or_imp,
    exists_eq_left]
  tauto

/-- For four distinct taxa some assignment on `{{a, b, c}, {b, c, d}, {d}}` forces both triplets
`ab|d` and `ac|d`. -/
private lemma exists_forced {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ P : TopologyAssignment ({{a, b, c}, {b, c, d}, {d}} : Finset (Finset α)),
      ∀ K, IsSupertree P.trees K →
        DisplaysTriplet K ⟨a, b, d⟩ ∧ DisplaysTriplet K ⟨a, c, d⟩ := by
  -- the caterpillar tree `((a, b), c), d`
  obtain ⟨H, hH, habH, habcH⟩ : ∃ H, IsBinaryHierarchy ({a, b, c, d} : Finset α) H ∧
      {a, b} ∈ H ∧ {a, b, c} ∈ H := by
    have h₁ := isBinaryHierarchy_combine (S := {a, b}) (isBinaryHierarchy_singleton a)
      (isBinaryHierarchy_singleton b) (by simpa using hab) (by ext; simp)
    have h₂ := isBinaryHierarchy_combine (S := {a, b, c}) h₁ (isBinaryHierarchy_singleton c)
      (by simp [hac.symm, hbc.symm]) (by ext; simp)
    have h₃ := isBinaryHierarchy_combine (S := {a, b, c, d}) h₂ (isBinaryHierarchy_singleton d)
      (by simp [had.symm, hbd.symm, hcd.symm]) (by ext; simp)
    exact ⟨_, h₃, by simp, by simp⟩
  refine ⟨⟨fun X => (H.image (· ∩ X.val)).erase ∅, H,
    isSupertree_iff.mpr ⟨biUnion_overlap a b c d ▸ hH, fun _ => rfl⟩⟩, fun K hK => ?_⟩
  obtain ⟨hKb, hKP⟩ := isSupertree_iff.mp hK
  have h₁ : ({a, b} : Finset α) ∈ (K.image (· ∩ ({a, b, c} : Finset α))).erase ∅ := by
    rw [hKP ⟨{a, b, c}, by simp⟩]
    refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_image.mpr ⟨_, habH, ?_⟩⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h₂ : ({b, c} : Finset α) ∈ (K.image (· ∩ ({b, c, d} : Finset α))).erase ∅ := by
    rw [hKP ⟨{b, c, d}, by simp⟩]
    refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_image.mpr ⟨_, habcH, ?_⟩⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, h'⟩ => ?_, fun h => by tauto⟩
    rcases h with rfl | h
    · simp [hab, hac, had] at h'
    · exact h
  obtain ⟨C, hC, hCe⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₁)
  obtain ⟨D, hD, hDe⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₂)
  have hCi : ∀ i, i ∈ C ∧ i ∈ ({a, b, c} : Finset α) ↔ i ∈ ({a, b} : Finset α) := fun i => by
    rw [← hCe, Finset.mem_inter]
  have hDi : ∀ i, i ∈ D ∧ i ∈ ({b, c, d} : Finset α) ↔ i ∈ ({b, c} : Finset α) := fun i => by
    rw [← hDe, Finset.mem_inter]
  have ha : a ∈ C := ((hCi a).mpr (by simp)).1
  have hb : b ∈ C := ((hCi b).mpr (by simp)).1
  have hb' : b ∈ D := ((hDi b).mpr (by simp)).1
  have hc' : c ∈ D := ((hDi c).mpr (by simp)).1
  have hc : c ∉ C := fun h => by simpa [hac.symm, hbc.symm] using (hCi c).mp ⟨h, by simp⟩
  have hd : d ∉ D := fun h => by simpa [hbd.symm, hcd.symm] using (hDi d).mp ⟨h, by simp⟩
  -- `C` and `D` meet in `b`, and only `D` contains `c`
  have ha' : a ∈ D := by_contra fun h => not_crossing hKb hC hD hb hb' ha h hc' hc
  exact ⟨⟨D, hD, ha', hb', hd⟩, D, hD, ha', hc', hd⟩

/-- For four distinct taxa a cross triple of a partition of `{{a, b, c}, {b, c, d}, {d}}` is
`{a, b, d}` or `{a, c, d}`. -/
private lemma eq_of_isCrossTriple {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {π : Finpartition ({{a, b, c}, {b, c, d}, {d}} : Finset (Finset α))} {T : Finset α}
    (hT : IsCrossTriple π T) : T = {a, b, d} ∨ T = {a, c, d} := by
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  rw [biUnion_overlap] at hsub
  -- a cross triple is contained in no member of the family
  have hmem : ∀ X ∈ ({{a, b, c}, {b, c, d}, {d}} : Finset (Finset α)), ¬ T ⊆ X :=
    fun X hX hTX => by
      obtain ⟨B, hB, hXB⟩ := π.exists_mem hX
      exact hcross B hB (hTX.trans (Finset.subset_biUnion_of_mem id hXB))
  have heq : ∀ {p q r : α}, T ⊆ {p, q, r} → T = {p, q, r} := fun hTZ =>
    Finset.eq_of_subset_of_card_le hTZ (hcard ▸ Finset.card_le_three)
  have hsub' : ∀ i ∈ T, i = a ∨ i = b ∨ i = c ∨ i = d := fun i hi => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hi
  by_cases hb : b ∈ T
  swap
  · refine Or.inr (heq fun i hi => ?_)
    rcases hsub' i hi with rfl | rfl | rfl | rfl <;> first | exact (hb hi).elim | simp
  by_cases hc : c ∈ T
  swap
  · refine Or.inl (heq fun i hi => ?_)
    rcases hsub' i hi with rfl | rfl | rfl | rfl <;> first | exact (hc hi).elim | simp
  by_cases ha : a ∈ T
  swap
  · refine (hmem {b, c, d} (by simp) fun i hi => ?_).elim
    rcases hsub' i hi with rfl | rfl | rfl | rfl <;> first | exact (ha hi).elim | simp
  by_cases hd : d ∈ T
  swap
  · refine (hmem {a, b, c} (by simp) fun i hi => ?_).elim
    rcases hsub' i hi with rfl | rfl | rfl | rfl <;> first | exact (hd hi).elim | simp
  have h₄ : ({a, b, c, d} : Finset α) ⊆ T := by simp [Finset.insert_subset_iff, ha, hb, hc, hd]
  have := Finset.card_le_card h₄
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at this
  omega

/-- For four distinct taxa the family `{{a, b, c}, {b, c, d}, {d}}` is an informative grove. -/
private lemma isInformativeGrove_overlap {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsInformativeGrove ({{a, b, c}, {b, c, d}, {d}} : Finset (Finset α)) := by
  obtain ⟨P, hP⟩ := exists_forced hab hac had hbc hbd hcd
  refine isInformativeGrove_iff.mpr ⟨isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_, ⊥, P,
    isInformativeFor_iff.mpr ⟨⟨a, b, d⟩, isCrossTriple_iff.mpr ⟨?_, ?_, ?_⟩, fun K hK =>
      (hP K hK).1⟩⟩
  · rintro ⟨T, hT⟩
    refine ⟨P, isInformativeFor_iff.mpr ?_⟩
    rcases eq_of_isCrossTriple hab hac had hbc hbd hcd hT with rfl | rfl
    · exact ⟨⟨a, b, d⟩, hT, fun K hK => (hP K hK).1⟩
    · exact ⟨⟨a, c, d⟩, hT, fun K hK => (hP K hK).2⟩
  · exact Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩
  · rw [biUnion_overlap]
    simp [Finset.insert_subset_iff]
  · intro B hB hBs
    obtain ⟨X, hX, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    rw [Finset.singleton_biUnion, id] at hBs
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hBs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · simp [had.symm, hbd.symm, hcd.symm] at hBs
    · simp [hab, hac, had] at hBs
    · simp [had] at hBs

/-! ### The counterexample -/

/-- For natural-number taxa the families `{{1,2,3},{2,3,4},{4}}` and `{{4,5,6},{5,6,7},{4}}`
are informative groves sharing a member, but their union is not an informative grove.
Union closure fails for informative groves. The source does not prove the two further claims
that nonempty maximal informative groves need not partition the database and that distinct
maximal informative groves need not be disjoint.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Proposition 3.11 and its proof)][fischer2011groves] (not read; unverified). -/
public theorem informativeGroveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {4}}
    let B : Finset (Finset ℕ) := {{4, 5, 6}, {5, 6, 7}, {4}}
    IsInformativeGrove A ∧ IsInformativeGrove B ∧ (A ∩ B).Nonempty ∧
      ¬ IsInformativeGrove (A ∪ B) ∧
      ¬ MaximalGrovesPartition (IsInformativeGrove (α := ℕ)) ∧
      ¬ GroveUnionClosed (IsInformativeGrove (α := ℕ)) ∧
      ¬ MaximalGrovesDisjoint (IsInformativeGrove (α := ℕ)) := by
  intro A B
  have hA : IsInformativeGrove A :=
    isInformativeGrove_overlap (a := 1) (b := 2) (c := 3) (d := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hB : IsInformativeGrove B := by
    have h := isInformativeGrove_overlap (a := 7) (b := 6) (c := 5) (d := 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have he : B = {{7, 6, 5}, {6, 5, 4}, {4}} := by decide
    rwa [he]
  have hAB : (A ∩ B).Nonempty := by decide
  have hU : ¬ IsInformativeGrove (A ∪ B) := fun h => by
    have he : A ∪ B = A ∪ {{4, 5, 6}, {5, 6, 7}} := by decide
    rw [he] at h
    exact not_isGrove_union (T := {1, 2, 5}) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (isInformativeGrove_iff.mp h).1
  have hmaxA : IsMaximalGrove IsInformativeGrove (A ∪ B) A := by
    have hX' : ∀ X ∈ A ∪ B, X ∉ A → X = {4, 5, 6} ∨ X = {5, 6, 7} := by decide
    refine isMaximalGrove_iff.mpr ⟨Finset.subset_union_left, hA, fun X hX hXA h => ?_⟩
    rw [← Finset.union_singleton] at h
    have hG := (isInformativeGrove_iff.mp h).1
    rcases hX' X hX hXA with rfl | rfl <;>
      exact not_isGrove_union (T := {1, 2, 5}) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hG
  have hmaxB : IsMaximalGrove IsInformativeGrove (A ∪ B) B := by
    have hX' : ∀ X ∈ A ∪ B, X ∉ B → X = {1, 2, 3} ∨ X = {2, 3, 4} := by decide
    refine isMaximalGrove_iff.mpr ⟨Finset.subset_union_right, hB, fun X hX hXB h => ?_⟩
    rw [← Finset.union_singleton] at h
    have hG := (isInformativeGrove_iff.mp h).1
    rcases hX' X hX hXB with rfl | rfl <;>
      exact not_isGrove_union (T := {2, 5, 6}) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hG
  have hne : A ≠ B := by decide
  have hdisj : ¬ Disjoint A B := Finset.not_disjoint_iff_nonempty_inter.mpr hAB
  refine ⟨hA, hB, hAB, hU, fun h => ?_, fun h => hU (groveUnionClosed_iff.mp h A B hA hB hAB),
    fun h => hdisj (maximalGrovesDisjoint_iff.mp h _ A B hmaxA hmaxB hne)⟩
  obtain ⟨π, hπ⟩ := maximalGrovesPartition_iff.mp h (A ∪ B)
  exact hdisj (π.disjoint ((hπ A).mpr ⟨by decide, hmaxA⟩) ((hπ B).mpr ⟨by decide, hmaxB⟩) hne)

end Domains.Biology.Phylogenetics.Groves
