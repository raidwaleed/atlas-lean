/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Cycle
public import MathlibExt.Combinatorics.SimpleGraph.Berge.TightColoring

/-! # Homogeneous pairs in Berge graphs

In a proper homogeneous pair, two disjoint sets `A` and `B` have both an edge and a nonedge between
them, and every other vertex is complete to `A` or has no neighbour in `A`, and likewise for `B`.
Moreover there are three other vertices, one of which is complete to `A` without neighbours in `B`,
and one of which is complete to `B` without neighbours in `A`. The M-joins of the first reference
are of this kind, but they ask for six nonempty parts.

We show that a finite Berge graph with a proper homogeneous pair is tight, if all its proper induced
subgraphs are perfect and all smaller Berge graphs are tight. If `A` or `B` is not a clique, both
are replaced by cliques between which the missing edges form a matching. This makes the graph
smaller. If both are cliques, we work in the complement.

Chudnovsky, Robertson, Seymour and Thomas credit Chvátal and Sbihi (1987) for the notion before
their M-join and cite their work in the proof of 1.1. The result here is for the induction and says
nothing about other minimal imperfect graphs.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (§1,
  M-joins and the proof of 1.1 from 1.2)][chudnovsky2006strong]
-/

@[expose] public section

universe u

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
  (IsPerfect lovasz_weak_perfect_graph_general)

variable {V : Type u} {G : SimpleGraph V} {A B : Set V} {c d z : V}

/-- A proper homogeneous pair has disjoint sides `A` and `B` with both an edge and a nonedge across
them. Each outside vertex is complete or anticomplete to each side. Of three distinct outside
vertices, `c` is adjacent within the pair just to `A`, `d` just to `B`, and `z` may be of any type.
Unlike an M-join, this allows a singleton side and does not require all four outside types. -/
structure ProperPair (G : SimpleGraph V) (A B : Set V) (c d z : V) : Prop where
  disj : Disjoint A B
  homA : ∀ x, x ∉ A → x ∉ B → (∀ y ∈ A, G.Adj x y) ∨ ∀ y ∈ A, ¬G.Adj x y
  homB : ∀ x, x ∉ A → x ∉ B → (∀ y ∈ B, G.Adj x y) ∨ ∀ y ∈ B, ¬G.Adj x y
  cA : ∀ y ∈ A, G.Adj c y
  cB : ∀ y ∈ B, ¬G.Adj c y
  dB : ∀ y ∈ B, G.Adj d y
  dA : ∀ y ∈ A, ¬G.Adj d y
  cOut : c ∉ A ∧ c ∉ B
  dOut : d ∉ A ∧ d ∉ B
  zOut : z ∉ A ∧ z ∉ B
  zc : z ≠ c
  zd : z ≠ d
  edge : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
  nonedge : ∃ x ∈ A, ∃ y ∈ B, ¬G.Adj x y

/-- The graph contains a proper homogeneous pair with three outside witnesses. -/
def HasProperPair (G : SimpleGraph V) : Prop := ∃ A B c d z, ProperPair G A B c d z

/- In the complement the pair keeps its properties, with `c` and `d` exchanged. -/
theorem ProperPair.compl (h : ProperPair G A B c d z) : ProperPair Gᶜ A B d c z where
  disj := h.disj
  homA x hA hB := (h.homA x hA hB).symm.imp
    (fun n y hy => ⟨fun e => hA (by rw [e]; exact hy), n y hy⟩) (fun p y hy q => q.2 (p y hy))
  homB x hA hB := (h.homB x hA hB).symm.imp
    (fun n y hy => ⟨fun e => hB (by rw [e]; exact hy), n y hy⟩) (fun p y hy q => q.2 (p y hy))
  cA y hy := ⟨fun e => h.dOut.1 (by rw [e]; exact hy), h.dA y hy⟩
  cB y hy q := q.2 (h.dB y hy)
  dB y hy := ⟨fun e => h.cOut.2 (by rw [e]; exact hy), h.cB y hy⟩
  dA y hy q := q.2 (h.cA y hy)
  cOut := h.dOut
  dOut := h.cOut
  zOut := h.zOut
  zc := h.zd
  zd := h.zc
  edge := by
    obtain ⟨x, hx, y, hy, n⟩ := h.nonedge
    exact ⟨x, hx, y, hy, ⟨fun e => Set.disjoint_left.mp h.disj hx (by rw [e]; exact hy), n⟩⟩
  nonedge := by
    obtain ⟨x, hx, y, hy, e⟩ := h.edge
    exact ⟨x, hx, y, hy, fun q => q.2 e⟩

/-- Enlarging a vertex set in a finite graph cannot decrease its induced clique number. -/
private theorem cliqueNum_induce_mono [Finite V] (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).cliqueNum ≤ (G.induce T).cliqueNum := by
  obtain ⟨Q, hQ⟩ := (G.induce S).exists_isNClique_cliqueNum
  let f := G.induceHomOfLE hST
  have hc : (G.induce T).IsClique (Q.map f.toEmbedding : Set T) :=
    hQ.isClique.finsetMap.mono f.toHom.map_le
  simpa only [Finset.card_map, hQ.card_eq] using hc.card_le_cliqueNum

/-- The clique number on the union of two sets in a finite graph is bounded by the sum of the two
induced clique numbers. -/
private theorem cliqueNum_union_le [Finite V] (G : SimpleGraph V) (A B : Set V) :
    (G.induce (A ∪ B)).cliqueNum ≤ (G.induce A).cliqueNum + (G.induce B).cliqueNum := by
  classical
  obtain ⟨Q, hQ⟩ := (G.induce (A ∪ B)).exists_isNClique_cliqueNum
  let QV : Finset V := Q.map (Function.Embedding.subtype _)
  have cl : ∀ x ∈ QV, ∀ y ∈ QV, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    obtain ⟨x', qx, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', qy, rfl⟩ := Finset.mem_map.mp hy
    exact hQ.isClique qx qy fun e => ne (by rw [e])
  have part (S : Set V) : (QV.subtype (· ∈ S)).card ≤ (G.induce S).cliqueNum := by
    apply IsClique.card_le_cliqueNum
    intro x hx y hy ne
    exact cl x.1 (Finset.mem_subtype.mp hx) y.1 (Finset.mem_subtype.mp hy)
      fun e => ne (Subtype.ext e)
  have split : QV.card ≤ (QV.subtype (· ∈ A)).card + (QV.subtype (· ∈ B)).card := by
    rw [Finset.card_subtype, Finset.card_subtype]
    refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨⟨x', hx'⟩, -, rfl⟩ := Finset.mem_map.mp hx
    rcases (Set.mem_union _ _ _).mp hx' with h₁ | h₁
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h₁⟩)
  have eq : QV.card = (G.induce (A ∪ B)).cliqueNum := by
    rw [Finset.card_map, hQ.card_eq]
  have := part A
  have := part B
  omega

/-- An embedding carries cliques to cliques. -/
private theorem clique_map_of_embedding {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G ↪g H) {Q : Finset U} (hQ : G.IsClique (Q : Set U)) :
    H.IsClique (Q.map f.toEmbedding : Set W) :=
  hQ.finsetMap.mono f.toHom.map_le

/-- Pulling a finite perfect graph back along a map from a finite set preserves perfection. Repeated
copies of a vertex are independent. -/
private theorem perfect_comap {U W : Type*} [Fintype U] [Fintype W]
    {H : SimpleGraph U} (hH : IsPerfect H) (f : W → U) : IsPerfect (H.comap f) := by
  intro s
  let g : s → U := fun x => f x
  let t := Set.range g
  let p : s → t := fun x => ⟨g x, x, rfl⟩
  let K := H.induce t
  change (K.comap p).chromaticNumber = ((K.comap p).cliqueNum : ℕ∞)
  have hp : Function.Surjective p := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let q := Function.surjInv hp
  have hq := Function.rightInverse_surjInv hp
  let qGraph : K ↪g K.comap p :=
    { toFun := q
      inj' := hq.injective
      map_rel_iff' := by
        intro x y
        change K.Adj (p (q x)) (p (q y)) ↔ K.Adj x y
        rw [hq x, hq y] }
  obtain ⟨Q, hQ⟩ := K.exists_isNClique_cliqueNum
  have hclique : K.cliqueNum ≤ (K.comap p).cliqueNum := by
    simpa [hQ.card_eq] using (clique_map_of_embedding qGraph hQ.isClique).card_le_cliqueNum
  apply le_antisymm ?_ (K.comap p).cliqueNum_le_chromaticNumber
  calc
    (K.comap p).chromaticNumber ≤ K.chromaticNumber :=
      chromaticNumber_mono_of_hom (SimpleGraph.Hom.comap p K)
    _ = (K.cliqueNum : ℕ∞) := hH t
    _ ≤ _ := by exact_mod_cast hclique

/-- **Palettes on a proper homogeneous pair.** Assume all proper induced subgraphs of the finite
graph are perfect. The two sides admit a joint colouring with palettes of sizes `ω(A)` and `ω(B)`
sharing at least `ω(A) + ω(B) - ω(A ∪ B)` colours. -/
private theorem ProperPair.palettes [Fintype V] (h : ProperPair G A B c d z)
    (hp : ProperPerfect G) :
    ∃ (κ : V → ℕ) (SA SB : Finset ℕ), SA.card = (G.induce A).cliqueNum ∧
      SB.card = (G.induce B).cliqueNum ∧
      (G.induce A).cliqueNum + (G.induce B).cliqueNum ≤
        (G.induce (A ∪ B)).cliqueNum + (SA ∩ SB).card ∧
      (∀ x ∈ A, κ x ∈ SA) ∧ (∀ y ∈ B, κ y ∈ SB) ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G.Adj x y → κ x ≠ κ y := by
  classical
  set a := (G.induce A).cliqueNum with ha
  set b := (G.induce B).cliqueNum with hb
  set t := (G.induce (A ∪ B)).cliqueNum with ht
  have hat : a ≤ t := cliqueNum_induce_mono G Set.subset_union_left
  have hbt : b ≤ t := cliqueNum_induce_mono G Set.subset_union_right
  have tab : t ≤ a + b := cliqueNum_union_le G A B
  -- the perfect graph on `A ∪ B ∪ {c, d}`
  let S : Set V := A ∪ B ∪ {c, d}
  have hS : S ≠ Set.univ := by
    intro e
    have hz : z ∈ S := by rw [e]; exact Set.mem_univ z
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with (hz | hz) | hz | hz
    · exact h.zOut.1 hz
    · exact h.zOut.2 hz
    · exact h.zc hz
    · exact h.zd hz
  let H := G.induce S
  have pH : IsPerfect H := hp S hS
  -- `c` replaced by a clique of `t - a` twins, `d` by one of `t - b` twins
  let g : (↥(A ∪ B) ⊕ (Fin (t - a) ⊕ Fin (t - b))) → S := fun w => match w with
    | .inl x => ⟨x.1, Or.inl x.2⟩
    | .inr (.inl _) => ⟨c, by simp [S]⟩
    | .inr (.inr _) => ⟨d, by simp [S]⟩
  let R : SimpleGraph (↥(A ∪ B) ⊕ (Fin (t - a) ⊕ Fin (t - b))) := (Hᶜ.comap g)ᶜ
  have pR : IsPerfect R := (lovasz_weak_perfect_graph_general _).mp
    (perfect_comap ((lovasz_weak_perfect_graph_general H).mp pH) g)
  have Radj (u v) : R.Adj u v ↔ u ≠ v ∧ (g u = g v ∨ G.Adj (g u).1 (g v).1) := by
    change (u ≠ v ∧ ¬(g u ≠ g v ∧ ¬G.Adj (g u).1 (g v).1)) ↔ _
    constructor
    · rintro ⟨ne, q⟩
      refine ⟨ne, ?_⟩
      by_contra no
      exact q ⟨fun e => no (Or.inl e), fun e => no (Or.inr e)⟩
    · rintro ⟨ne, q⟩
      exact ⟨ne, fun r => q.elim r.1 r.2⟩
  have cAB : c ∉ A ∪ B := by
    rintro (q | q)
    exacts [h.cOut.1 q, h.cOut.2 q]
  have dAB : d ∉ A ∪ B := by
    rintro (q | q)
    exacts [h.dOut.1 q, h.dOut.2 q]
  have xc (x : ↥(A ∪ B)) (i : Fin (t - a)) : g (.inl x) ≠ g (.inr (.inl i)) := fun q =>
    cAB (by have e : x.1 = c := congrArg Subtype.val q; rw [← e]; exact x.2)
  have xd (x : ↥(A ∪ B)) (j : Fin (t - b)) : g (.inl x) ≠ g (.inr (.inr j)) := fun q =>
    dAB (by have e : x.1 = d := congrArg Subtype.val q; rw [← e]; exact x.2)
  -- the clique number of `R` is `t`
  have ωR : R.cliqueNum ≤ t := by
    obtain ⟨Q, hQ⟩ := R.exists_isNClique_cliqueNum
    rw [← hQ.card_eq]
    let QW : Finset ↥(A ∪ B) := Q.toLeft
    let Q₁ : Finset (Fin (t - a)) := Q.toRight.toLeft
    let Q₂ : Finset (Fin (t - b)) := Q.toRight.toRight
    have mW {x} (hx : x ∈ QW) : Sum.inl x ∈ Q := Finset.mem_toLeft.mp hx
    have m₁ {i} (hi : i ∈ Q₁) : Sum.inr (Sum.inl i) ∈ Q :=
      Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi)
    have m₂ {j} (hj : j ∈ Q₂) : Sum.inr (Sum.inr j) ∈ Q :=
      Finset.mem_toRight.mp (Finset.mem_toRight.mp hj)
    have split : Q.card = QW.card + Q₁.card + Q₂.card := by
      have u : Q.toLeft.card + Q.toRight.card = Q.card := Finset.card_toLeft_add_card_toRight
      have v : Q.toRight.toLeft.card + Q.toRight.toRight.card = Q.toRight.card :=
        Finset.card_toLeft_add_card_toRight
      change Q.card = Q.toLeft.card + Q.toRight.toLeft.card + Q.toRight.toRight.card
      omega
    have q₁ : Q₁.card ≤ t - a := (Finset.card_le_univ _).trans (by simp)
    have q₂ : Q₂.card ≤ t - b := (Finset.card_le_univ _).trans (by simp)
    -- the part in `A ∪ B` is a clique of `G` lying in any `P` containing it
    have part (P : Set V) (hP : ∀ x ∈ QW, x.1 ∈ P) : QW.card ≤ (G.induce P).cliqueNum := by
      let f : {x // x ∈ QW} ↪ ↥P := ⟨fun x => ⟨x.1.1, hP x.1 x.2⟩, fun x y e =>
        Subtype.ext (Subtype.ext (by simpa using e))⟩
      have hc : (G.induce P).IsClique (QW.attach.map f : Set ↥P) := by
        intro x hx y hy ne
        obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', -, rfl⟩ := Finset.mem_map.mp hy
        have xy : x'.1 ≠ y'.1 := fun q => ne (by rw [Subtype.ext q])
        have e : R.Adj (Sum.inl x'.1) (Sum.inl y'.1) :=
          hQ.isClique (mW x'.2) (mW y'.2) fun q => xy (Sum.inl_injective q)
        rcases ((Radj _ _).mp e).2 with q | q
        · have q' : (g (Sum.inl x'.1)).1 = (g (Sum.inl y'.1)).1 := congrArg Subtype.val q
          exact absurd (Subtype.ext (show x'.1.1 = y'.1.1 from q')) xy
        · exact q
      have := hc.card_le_cliqueNum
      rwa [Finset.card_map, Finset.card_attach] at this
    have inA : Q₁.Nonempty → ∀ x ∈ QW, x.1 ∈ A := by
      rintro ⟨i, hi⟩ x hx
      have e : R.Adj (Sum.inl x) (Sum.inr (Sum.inl i)) :=
        hQ.isClique (mW hx) (m₁ hi) Sum.inl_ne_inr
      rcases ((Radj _ _).mp e).2 with q | q
      · exact absurd q (xc x i)
      · have q' : G.Adj x.1 c := q
        rcases x.2 with hA | hB
        · exact hA
        · exact absurd q'.symm (h.cB _ hB)
    have inB : Q₂.Nonempty → ∀ x ∈ QW, x.1 ∈ B := by
      rintro ⟨j, hj⟩ x hx
      have e : R.Adj (Sum.inl x) (Sum.inr (Sum.inr j)) :=
        hQ.isClique (mW hx) (m₂ hj) Sum.inl_ne_inr
      rcases ((Radj _ _).mp e).2 with q | q
      · exact absurd q (xd x j)
      · have q' : G.Adj x.1 d := q
        rcases x.2 with hA | hB
        · exact absurd q'.symm (h.dA _ hA)
        · exact hB
    rw [split]
    rcases Q₁.eq_empty_or_nonempty with e₁ | n₁ <;> rcases Q₂.eq_empty_or_nonempty with e₂ | n₂
    · rw [e₁, e₂, Finset.card_empty, Finset.card_empty]
      have := part (A ∪ B) fun x _ => x.2
      omega
    · rw [e₁, Finset.card_empty]
      have := part B (inB n₂)
      omega
    · rw [e₂, Finset.card_empty]
      have := part A (inA n₁)
      omega
    · have hQW : QW = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        Set.disjoint_left.mp h.disj (inA n₁ x hx) (inB n₂ x hx)
      rw [hQW, Finset.card_empty]
      omega
  obtain ⟨Q, hQ, hcol⟩ := tight_of_perfect pR
  obtain ⟨κR⟩ := hcol.mono (hQ.card_le_cliqueNum.trans ωR)
  -- the palettes
  let C₁ : Finset (Fin t) := Finset.univ.image fun i : Fin (t - a) => κR (.inr (.inl i))
  let C₂ : Finset (Fin t) := Finset.univ.image fun j : Fin (t - b) => κR (.inr (.inr j))
  have i₁ : Function.Injective fun i : Fin (t - a) => κR (.inr (.inl i)) := by
    intro i i' e
    by_contra ne
    have f : R.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) :=
      (Radj _ _).mpr ⟨fun q => ne (Sum.inl_injective (Sum.inr_injective q)), Or.inl rfl⟩
    exact κR.valid f e
  have i₂ : Function.Injective fun j : Fin (t - b) => κR (.inr (.inr j)) := by
    intro j j' e
    by_contra ne
    have f : R.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) :=
      (Radj _ _).mpr ⟨fun q => ne (Sum.inr_injective (Sum.inr_injective q)), Or.inl rfl⟩
    exact κR.valid f e
  have c₁ : C₁.card = t - a := by
    rw [Finset.card_image_of_injective _ i₁, Finset.card_univ, Fintype.card_fin]
  have c₂ : C₂.card = t - b := by
    rw [Finset.card_image_of_injective _ i₂, Finset.card_univ, Fintype.card_fin]
  let SA : Finset ℕ := (Finset.univ \ C₁).image Fin.val
  let SB : Finset ℕ := (Finset.univ \ C₂).image Fin.val
  let κ : V → ℕ := fun x => if hx : x ∈ A ∪ B then (κR (.inl ⟨x, hx⟩) : ℕ) else 0
  have κv {x} (hx : x ∈ A ∪ B) : κ x = (κR (.inl ⟨x, hx⟩) : ℕ) := dite_eq_left hx
  refine ⟨κ, SA, SB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, c₁]
    omega
  · rw [Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, c₂]
    omega
  · have sub : SA ∪ SB ⊆ Finset.range t := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk <;>
        (obtain ⟨col, -, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr col.2)
    have u := Finset.card_le_card sub
    have w := Finset.card_union_add_card_inter SA SB
    have sa : SA.card = a := by
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, c₁]
      omega
    have sb : SB.card = b := by
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, c₂]
      omega
    rw [Finset.card_range] at u
    omega
  · intro x hx
    have hx' : x ∈ A ∪ B := Or.inl hx
    rw [κv hx']
    refine Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro q
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp q
    have f : R.Adj (Sum.inr (Sum.inl i)) (Sum.inl ⟨x, hx'⟩) :=
      (Radj _ _).mpr ⟨Sum.inr_ne_inl, Or.inr (h.cA x hx)⟩
    exact κR.valid f hi
  · intro y hy
    have hy' : y ∈ A ∪ B := Or.inr hy
    rw [κv hy']
    refine Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro q
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp q
    have f : R.Adj (Sum.inr (Sum.inr j)) (Sum.inl ⟨y, hy'⟩) :=
      (Radj _ _).mpr ⟨Sum.inr_ne_inl, Or.inr (h.dB y hy)⟩
    exact κR.valid f hj
  · intro x hx y hy e q
    rw [κv hx, κv hy] at q
    have f : R.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) :=
      (Radj _ _).mpr ⟨fun r => e.ne (congrArg Subtype.val (Sum.inl_injective r)), Or.inr e⟩
    exact κR.valid f (Fin.ext q)

/-- The replacement graph retains the outside vertices and gives each side a clique. -/
private abbrev ShrinkV (A B : Set V) (a b : ℕ) := {x : V // x ∉ A ∧ x ∉ B} ⊕ (Fin a ⊕ Fin b)

/-- Adjacency in the smaller graph: an outside vertex is adjacent to all vertices of a new clique if
it is adjacent to the representative `α` or `β` of that side, and to none of them otherwise. Between
the two new cliques only the pairs with equal numbers below `m` are missing. -/
private def shrinkAdj (G : SimpleGraph V) (A B : Set V) (α β : V) (a b m : ℕ) :
    ShrinkV A B a b → ShrinkV A B a b → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr (.inl _) => G.Adj x α
  | .inl x, .inr (.inr _) => G.Adj x β
  | .inr (.inl _), .inl y => G.Adj y α
  | .inr (.inr _), .inl y => G.Adj y β
  | .inr (.inl i), .inr (.inl i') => i ≠ i'
  | .inr (.inr j), .inr (.inr j') => j ≠ j'
  | .inr (.inl i), .inr (.inr j) => ¬((i : ℕ) = j ∧ (i : ℕ) < m)
  | .inr (.inr j), .inr (.inl i) => ¬((i : ℕ) = j ∧ (i : ℕ) < m)

/-- The replacement cliques have sizes `a` and `b`; equal indices below `m` specify the missing
cross edges. -/
private def shrink (G : SimpleGraph V) (A B : Set V) (α β : V) (a b m : ℕ) :
    SimpleGraph (ShrinkV A B a b) where
  Adj := shrinkAdj G A B α β a b m
  symm := ⟨by
    rintro (x | i | j) (y | i' | j') h <;> simp only [shrinkAdj] at h ⊢ <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun v h => by
    rcases v with x | i | j <;> simp only [shrinkAdj] at h <;> first | exact h.ne rfl | exact h rfl⟩

/-- For a proper pair in a finite graph, replacing each side by a clique of its clique number
reduces the vertex count if at least one side is not a clique. -/
private theorem ProperPair.card_shrink_lt [Finite V] (h : ProperPair G A B c d z)
    (ncl : ¬(G.IsClique A ∧ G.IsClique B)) :
    Nat.card (ShrinkV A B (G.induce A).cliqueNum (G.induce B).cliqueNum) < Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  have le (S : Set V) : (G.induce S).cliqueNum ≤ Nat.card S := by
    obtain ⟨Q, hQ⟩ := (G.induce S).exists_isNClique_cliqueNum
    rw [← hQ.card_eq, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ Q
  have lt (S : Set V) (n : ¬G.IsClique S) : (G.induce S).cliqueNum < Nat.card S := by
    obtain ⟨Q, hQ⟩ := (G.induce S).exists_isNClique_cliqueNum
    rw [← hQ.card_eq, Nat.card_eq_fintype_card]
    refine lt_of_le_of_ne (Finset.card_le_univ Q) fun e => n ?_
    have hU : Q = Finset.univ := Finset.eq_univ_of_card Q e
    intro x hx y hy ne
    have mx : (⟨x, hx⟩ : S) ∈ Q := hU ▸ Finset.mem_univ _
    have my : (⟨y, hy⟩ : S) ∈ Q := hU ▸ Finset.mem_univ _
    exact hQ.isClique mx my fun q => ne (congrArg Subtype.val q)
  have h1 := Set.ncard_add_ncard_compl (A ∪ B)
  have h2 := Set.ncard_union_eq h.disj
  have h3 : Nat.card {x : V // x ∉ A ∧ x ∉ B} = (A ∪ B)ᶜ.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  have fa : Nat.card (Fin (G.induce A).cliqueNum) = (G.induce A).cliqueNum := by simp
  have fb : Nat.card (Fin (G.induce B).cliqueNum) = (G.induce B).cliqueNum := by simp
  change Nat.card ({x : V // x ∉ A ∧ x ∉ B} ⊕ (Fin (G.induce A).cliqueNum ⊕
    Fin (G.induce B).cliqueNum)) < Nat.card V
  rw [Nat.card_sum, Nat.card_sum, fa, fb, h3, ← h1, h2]
  have la := le A
  have lb := le B
  rw [Nat.card_coe_set_eq] at la lb
  rcases not_and_or.mp ncl with n | n
  · have := lt A n
    rw [Nat.card_coe_set_eq] at this
    omega
  · have := lt B n
    rw [Nat.card_coe_set_eq] at this
    omega

/-- For a finite graph with a proper pair, using the two clique numbers as replacement sizes and
their sum minus `ω(A ∪ B)` as the matching size does not increase the clique number. -/
private theorem ProperPair.cliqueNum_shrink [Finite V] (h : ProperPair G A B c d z) {α β : V}
    (hα : α ∈ A) (hβ : β ∈ B) :
    (shrink G A B α β (G.induce A).cliqueNum (G.induce B).cliqueNum
      ((G.induce A).cliqueNum + (G.induce B).cliqueNum - (G.induce (A ∪ B)).cliqueNum)).cliqueNum
      ≤ G.cliqueNum := by
  classical
  set a := (G.induce A).cliqueNum with ha
  set b := (G.induce B).cliqueNum with hb
  set t := (G.induce (A ∪ B)).cliqueNum with ht
  set m := a + b - t with hm
  have hat : a ≤ t := cliqueNum_induce_mono G Set.subset_union_left
  have hbt : b ≤ t := cliqueNum_induce_mono G Set.subset_union_right
  have tab : t ≤ a + b := cliqueNum_union_le G A B
  set G' := shrink G A B α β a b m with hG'
  obtain ⟨Q, hQ⟩ := G'.exists_isNClique_cliqueNum
  rw [← hQ.card_eq]
  -- the three parts of the clique
  let O : Finset {x : V // x ∉ A ∧ x ∉ B} := Q.toLeft
  let PA : Finset (Fin a) := Q.toRight.toLeft
  let PB : Finset (Fin b) := Q.toRight.toRight
  have mO {x} (hx : x ∈ O) : Sum.inl x ∈ Q := Finset.mem_toLeft.mp hx
  have mA {i} (hi : i ∈ PA) : Sum.inr (Sum.inl i) ∈ Q :=
    Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi)
  have mB {j} (hj : j ∈ PB) : Sum.inr (Sum.inr j) ∈ Q :=
    Finset.mem_toRight.mp (Finset.mem_toRight.mp hj)
  have split : Q.card = O.card + PA.card + PB.card := by
    have u : Q.toLeft.card + Q.toRight.card = Q.card := Finset.card_toLeft_add_card_toRight
    have v : Q.toRight.toLeft.card + Q.toRight.toRight.card = Q.toRight.card :=
      Finset.card_toLeft_add_card_toRight
    change Q.card = Q.toLeft.card + Q.toRight.toLeft.card + Q.toRight.toRight.card
    omega
  -- the outside part as vertices of `G`
  let OV : Finset V := O.map (Function.Embedding.subtype _)
  have OVcard : OV.card = O.card := Finset.card_map _
  have OVclique : ∀ x ∈ OV, ∀ y ∈ OV, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have e : G'.Adj (Sum.inl x') (Sum.inl y') :=
      hQ.isClique (mO hx') (mO hy') fun q => ne (by rw [Sum.inl_injective q])
    exact e
  -- an outside vertex of the clique next to a new vertex is complete to that side
  have fullA : PA.Nonempty → ∀ x ∈ OV, ∀ y ∈ A, G.Adj x y := by
    rintro ⟨i, hi⟩ x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    have e : G'.Adj (Sum.inl x') (Sum.inr (Sum.inl i)) :=
      hQ.isClique (mO hx') (mA hi) Sum.inl_ne_inr
    exact (h.homA x'.1 x'.2.1 x'.2.2).resolve_right (fun n => n α hα e) y hy
  have fullB : PB.Nonempty → ∀ x ∈ OV, ∀ y ∈ B, G.Adj x y := by
    rintro ⟨j, hj⟩ x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    have e : G'.Adj (Sum.inl x') (Sum.inr (Sum.inr j)) :=
      hQ.isClique (mO hx') (mB hj) Sum.inl_ne_inr
    exact (h.homB x'.1 x'.2.1 x'.2.2).resolve_right (fun n => n β hβ e) y hy
  -- a clique `K` of `G` inside `S`, complete to `OV`, gives a clique of size `|OV| + |K|`
  have glue (S : Set V) (hS : ∀ x ∈ OV, ∀ y ∈ S, G.Adj x y) :
      OV.card + (G.induce S).cliqueNum ≤ G.cliqueNum := by
    obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
    let KV : Finset V := K.map (Function.Embedding.subtype _)
    have disj : Disjoint OV KV := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx'
      exact (hS _ hx _ y.2).ne rfl
    have cl : G.IsClique ((OV ∪ KV : Finset V) : Set V) := by
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact OVclique x hx y hy ne
      · obtain ⟨y', -, rfl⟩ := Finset.mem_map.mp hy; exact hS x hx _ y'.2
      · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx; exact (hS y hy _ x'.2).symm
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact hK.isClique hx' hy' (fun q => ne (by rw [q]))
    have kc : KV.card = (G.induce S).cliqueNum := (Finset.card_map _).trans hK.card_eq
    have := cl.card_le_cliqueNum
    rw [Finset.card_union_of_disjoint disj] at this
    omega
  have PAle : PA.card ≤ a := (Finset.card_le_univ PA).trans (by simp)
  have PBle : PB.card ≤ b := (Finset.card_le_univ PB).trans (by simp)
  -- the two parts share no index below `m`
  have both (na : PA.Nonempty) (nb : PB.Nonempty) : PA.card + PB.card ≤ t := by
    let PAv : Finset ℕ := PA.image Fin.val
    let PBv : Finset ℕ := PB.image Fin.val
    have cA : PAv.card = PA.card := Finset.card_image_of_injective _ Fin.val_injective
    have cB : PBv.card = PB.card := Finset.card_image_of_injective _ Fin.val_injective
    have lo : ∀ k ∈ PAv ∩ PBv, m ≤ k := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).2
      by_contra lt
      have e : G'.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) :=
        hQ.isClique (mA hi) (mB hj) fun q => Sum.inl_ne_inr (Sum.inr_injective q)
      have e' : ¬((i : ℕ) = j ∧ (i : ℕ) < m) := e
      exact e' ⟨hji.symm, not_le.mp lt⟩
    have w := Finset.card_union_add_card_inter PAv PBv
    rcases le_total a b with hab | hab
    · have u : (PAv ∪ PBv).card ≤ b := by
        refine (Finset.card_le_card (t := Finset.range b) ?_).trans (by simp)
        intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (lt_of_lt_of_le i.2 hab)
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr j.2
      have v : (PAv ∩ PBv).card ≤ a - m := by
        refine (Finset.card_le_card (t := Finset.Ico m a) ?_).trans (by simp)
        intro k hk
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
        exact Finset.mem_Ico.mpr ⟨lo _ hk, i.2⟩
      omega
    · have u : (PAv ∪ PBv).card ≤ a := by
        refine (Finset.card_le_card (t := Finset.range a) ?_).trans (by simp)
        intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr i.2
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (lt_of_lt_of_le j.2 hab)
      have v : (PAv ∩ PBv).card ≤ b - m := by
        refine (Finset.card_le_card (t := Finset.Ico m b) ?_).trans (by simp)
        intro k hk
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨lo _ hk, j.2⟩
      omega
  rw [split, ← OVcard]
  rcases PA.eq_empty_or_nonempty with ea | na <;> rcases PB.eq_empty_or_nonempty with eb | nb
  · rw [ea, eb, Finset.card_empty, Finset.card_empty]
    have cl : G.IsClique (OV : Set V) := fun x hx y hy ne => OVclique x hx y hy ne
    have := cl.card_le_cliqueNum
    omega
  · rw [ea, Finset.card_empty]
    have := glue B (fullB nb)
    omega
  · rw [eb, Finset.card_empty]
    have := glue A (fullA na)
    omega
  · have := both na nb
    have := glue (A ∪ B) fun x hx y hy => Or.elim hy (fullA na x hx y) (fullB nb x hx y)
    omega

/-- Adjacency in the smaller graph. -/
private theorem shrink_adj {G : SimpleGraph V} {A B : Set V} {α β : V} {a b m : ℕ}
    {u v : ShrinkV A B a b} :
    (shrink G A B α β a b m).Adj u v ↔ shrinkAdj G A B α β a b m u v := Iff.rfl

/-- Back from the smaller graph: outside vertices stay, the new cliques go to `α₀` and `β₀`. -/
private def shrinkBack {A B : Set V} {a b : ℕ} (α₀ β₀ : V) : ShrinkV A B a b → V
  | .inl x => x.1
  | .inr (.inl _) => α₀
  | .inr (.inr _) => β₀

/-- A set of vertices of the smaller graph with at most one vertex in each new clique maps back
into `G` with the same adjacencies, once the representatives `α₀`, `β₀` match the one pair of new
vertices it may contain. -/
private theorem ProperPair.pull_with (h : ProperPair G A B c d z) {α β α₀ β₀ : V} (hα : α ∈ A)
    (hβ : β ∈ B) (hα₀ : α₀ ∈ A) (hβ₀ : β₀ ∈ B) {a b m : ℕ} (X : Set (ShrinkV A B a b))
    (oneA : ∀ i i', (Sum.inr (Sum.inl i) : ShrinkV A B a b) ∈ X →
      (Sum.inr (Sum.inl i') : ShrinkV A B a b) ∈ X → i = i')
    (oneB : ∀ j j', (Sum.inr (Sum.inr j) : ShrinkV A B a b) ∈ X →
      (Sum.inr (Sum.inr j') : ShrinkV A B a b) ∈ X → j = j')
    (cross : ∀ i j, (Sum.inr (Sum.inl i) : ShrinkV A B a b) ∈ X →
      (Sum.inr (Sum.inr j) : ShrinkV A B a b) ∈ X → (G.Adj α₀ β₀ ↔ ¬((i : ℕ) = j ∧ (i : ℕ) < m))) :
    Set.InjOn (shrinkBack α₀ β₀) X ∧ ∀ u ∈ X, ∀ v ∈ X,
      (G.Adj (shrinkBack α₀ β₀ u) (shrinkBack α₀ β₀ v) ↔ (shrink G A B α β a b m).Adj u v) := by
  have homα (x : {x : V // x ∉ A ∧ x ∉ B}) : G.Adj x.1 α₀ ↔ G.Adj x.1 α := by
    rcases h.homA x.1 x.2.1 x.2.2 with p | p
    · exact iff_of_true (p _ hα₀) (p _ hα)
    · exact iff_of_false (p _ hα₀) (p _ hα)
  have homβ (x : {x : V // x ∉ A ∧ x ∉ B}) : G.Adj x.1 β₀ ↔ G.Adj x.1 β := by
    rcases h.homB x.1 x.2.1 x.2.2 with p | p
    · exact iff_of_true (p _ hβ₀) (p _ hβ)
    · exact iff_of_false (p _ hβ₀) (p _ hβ)
  have nAB : α₀ ≠ β₀ := fun e => Set.disjoint_left.mp h.disj hα₀ (by rw [e]; exact hβ₀)
  refine ⟨?_, ?_⟩
  · rintro (x | i | j) hu (y | i' | j') hv e <;> simp only [shrinkBack] at e <;>
      first
        | exact congrArg Sum.inl (Subtype.ext e)
        | exact (x.2.1 (by rw [e]; exact hα₀)).elim
        | exact (x.2.2 (by rw [e]; exact hβ₀)).elim
        | exact (y.2.1 (by rw [← e]; exact hα₀)).elim
        | exact (y.2.2 (by rw [← e]; exact hβ₀)).elim
        | exact (nAB e).elim
        | exact (nAB e.symm).elim
        | rw [oneA i i' hu hv]
        | rw [oneB j j' hu hv]
  · rintro (x | i | j) hu (y | i' | j') hv <;> simp only [shrink_adj, shrinkAdj, shrinkBack] <;>
      first
        | exact homα x
        | exact homβ x
        | exact (G.adj_comm _ _).trans (homα y)
        | exact (G.adj_comm _ _).trans (homβ y)
        | exact cross i j' hu hv
        | exact (G.adj_comm _ _).trans (cross i' j hv hu)
        | (rw [oneA i i' hu hv]; simp)
        | (rw [oneB j j' hu hv]; simp)

/-- The representatives can always be chosen, from the edge and the non-edge between `A` and `B`. -/
private theorem ProperPair.pull (h : ProperPair G A B c d z) {α β : V} (hα : α ∈ A) (hβ : β ∈ B)
    {a b m : ℕ} (X : Set (ShrinkV A B a b))
    (oneA : ∀ i i', (Sum.inr (Sum.inl i) : ShrinkV A B a b) ∈ X →
      (Sum.inr (Sum.inl i') : ShrinkV A B a b) ∈ X → i = i')
    (oneB : ∀ j j', (Sum.inr (Sum.inr j) : ShrinkV A B a b) ∈ X →
      (Sum.inr (Sum.inr j') : ShrinkV A B a b) ∈ X → j = j') :
    ∃ φ : ShrinkV A B a b → V, Set.InjOn φ X ∧ ∀ u ∈ X, ∀ v ∈ X,
      (G.Adj (φ u) (φ v) ↔ (shrink G A B α β a b m).Adj u v) := by
  classical
  obtain ⟨x₁, hx₁, y₁, hy₁, e₁⟩ := h.edge
  obtain ⟨x₀, hx₀, y₀, hy₀, e₀⟩ := h.nonedge
  by_cases P : ∃ i j, (Sum.inr (Sum.inl i) : ShrinkV A B a b) ∈ X ∧
      (Sum.inr (Sum.inr j) : ShrinkV A B a b) ∈ X ∧ ((i : ℕ) = j ∧ (i : ℕ) < m)
  · obtain ⟨i₀, j₀, hi₀, hj₀, p⟩ := P
    refine ⟨_, h.pull_with hα hβ hx₀ hy₀ X oneA oneB fun i j hi hj => ?_⟩
    rw [oneA i i₀ hi hi₀, oneB j j₀ hj hj₀]
    exact iff_of_false e₀ (not_not.mpr p)
  · refine ⟨_, h.pull_with hα hβ hx₁ hy₁ X oneA oneB fun i j hi hj => ?_⟩
    exact iff_of_true e₁ fun q => P ⟨i, j, hi, hj, q⟩

/-- Two cliques such that every other vertex is complete or anticomplete to each of them, and
whose missing edges in between form a matching. -/
private structure Matched {W : Type*} (H : SimpleGraph W) (P Q : Set W) : Prop where
  clP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y
  clQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → H.Adj x y
  homP : ∀ x, x ∉ P → x ∉ Q → ∀ y ∈ P, ∀ y' ∈ P, H.Adj x y → H.Adj x y'
  homQ : ∀ x, x ∉ P → x ∉ Q → ∀ y ∈ Q, ∀ y' ∈ Q, H.Adj x y → H.Adj x y'
  oneP : ∀ x ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, ¬H.Adj x y → ¬H.Adj x y' → y = y'
  oneQ : ∀ y ∈ Q, ∀ x ∈ P, ∀ x' ∈ P, ¬H.Adj y x → ¬H.Adj y x' → x = x'

section Matched

variable {W : Type*} {H : SimpleGraph W} {P Q : Set W}

private theorem Matched.swap (h : Matched H P Q) : Matched H Q P where
  clP := h.clQ
  clQ := h.clP
  homP x hx hx' := h.homQ x hx' hx
  homQ x hx hx' := h.homP x hx' hx
  oneP := h.oneQ
  oneQ := h.oneP

/-- A hole of length at least five cannot traverse two consecutive vertices of a matched
clique `P`. -/
private theorem Matched.hole_next (h : Matched H P Q) {k : ℕ} (hk : 5 ≤ k)
    (f : cycleGraph k ↪g H) {p q : Fin k} (hp : f p ∈ P) (hq : f q ∈ P)
    (n : q.val = p.val + 1 ∨ p.val + 1 = k ∧ q.val = 0) : False := by
  obtain ⟨r, hr⟩ := exists_before p
  obtain ⟨s, hs⟩ := exists_after q
  have adj (u v : Fin k) := (f.map_adj_iff (v := u) (w := v)).trans
    (cycleGraph_adj_iff_val (by omega) u v)
  have lp := p.isLt
  have lq := q.isLt
  have lr := r.isLt
  have ls := s.isLt
  have rq : ¬H.Adj (f r) (f q) := fun e => by have := (adj r q).mp e; omega
  have sp : ¬H.Adj (f s) (f p) := fun e => by have := (adj s p).mp e; omega
  have rs : ¬H.Adj (f r) (f s) := fun e => by have := (adj r s).mp e; omega
  have rq' : f r ≠ f q := f.injective.ne fun e => by have := congrArg Fin.val e; omega
  have sp' : f s ≠ f p := f.injective.ne fun e => by have := congrArg Fin.val e; omega
  have rs' : f r ≠ f s := f.injective.ne fun e => by have := congrArg Fin.val e; omega
  have rQ : f r ∈ Q := by
    by_contra nQ
    have nP : f r ∉ P := fun m => rq (h.clP _ m _ hq rq')
    exact rq (h.homP _ nP nQ _ hp _ hq ((adj r p).mpr (Or.inl hr)))
  have sQ : f s ∈ Q := by
    by_contra nQ
    have nP : f s ∉ P := fun m => sp (h.clP _ m _ hp sp')
    exact sp (h.homP _ nP nQ _ hq _ hp ((adj s q).mpr (Or.inr hs)))
  exact rs (h.clQ _ rQ _ sQ rs')

/-- A hole of length at least five meets a matched clique `P` at most once. -/
private theorem Matched.hole (h : Matched H P Q) {k : ℕ} (hk : 5 ≤ k)
    (f : cycleGraph k ↪g H) {p q : Fin k} (hp : f p ∈ P) (hq : f q ∈ P) : p = q := by
  by_contra ne
  have e := f.map_adj_iff.mp (h.clP _ hp _ hq (f.injective.ne ne))
  rcases (cycleGraph_adj_iff_val (by omega) p q).mp e with n | n
  · exact h.hole_next hk f hp hq n
  · exact h.hole_next hk f hq hp n

/-- In the complement `P` is stable. -/
private theorem Matched.stable (h : Matched H P Q) {w y : W} (hy : y ∈ P) (e : Hᶜ.Adj w y) :
    w ∉ P := by
  intro hw
  rw [compl_adj] at e
  exact e.2 (h.clP w hw y hy e.1)

/-- In the complement, if a vertex outside `P` and `Q` has a neighbour in `P`, then all of `P` is
adjacent to it. -/
private theorem Matched.share (h : Matched H P Q) {w y y' : W} (nP : w ∉ P) (nQ : w ∉ Q)
    (hy : y ∈ P) (hy' : y' ∈ P) (e : Hᶜ.Adj w y) : Hᶜ.Adj w y' := by
  rw [compl_adj] at e ⊢
  refine ⟨?_, fun e' => e.2 (h.homP w nP nQ y' hy' y hy e')⟩
  rintro rfl
  exact nP hy'

/-- In the complement, of two neighbours of a vertex of `P` one is outside `P` and `Q`. -/
private theorem Matched.outer (h : Matched H P Q) {w u v : W} (hw : w ∈ P) (uv : u ≠ v)
    (eu : Hᶜ.Adj u w) (ev : Hᶜ.Adj v w) : (u ∉ P ∧ u ∉ Q) ∨ (v ∉ P ∧ v ∉ Q) := by
  have nu := h.stable hw eu
  have nv := h.stable hw ev
  rw [compl_adj] at eu ev
  by_cases hu : u ∈ Q
  · by_cases hv : v ∈ Q
    · exact absurd (h.oneP w hw u hu v hv (fun e => eu.2 e.symm) (fun e => ev.2 e.symm)) uv
    · exact Or.inr ⟨nv, hv⟩
  · exact Or.inl ⟨nu, hu⟩

/-- On an odd antihole of length at least five, two vertices of the matched clique `P` cannot occur
two positions apart. -/
private theorem Matched.antihole_next (h : Matched H P Q) {k : ℕ} (hk : 5 ≤ k) (ho : Odd k)
    (f : cycleGraph k ↪g Hᶜ) {p x q : Fin k} (hp : f p ∈ P) (hq : f q ∈ P)
    (px : x.val = p.val + 1 ∨ p.val + 1 = k ∧ x.val = 0)
    (xq : q.val = x.val + 1 ∨ x.val + 1 = k ∧ q.val = 0) : False := by
  obtain ⟨r, hr⟩ := exists_before p
  obtain ⟨y, hy⟩ := exists_before r
  obtain ⟨s, hs⟩ := exists_after q
  have adj (u v : Fin k) := (f.map_adj_iff (v := u) (w := v)).trans
    (cycleGraph_adj_iff_val (by omega) u v)
  have lp := p.isLt
  have lx := x.isLt
  have lq := q.isLt
  have lr := r.isLt
  have ly := y.isLt
  have ls := s.isLt
  have rp : Hᶜ.Adj (f r) (f p) := (adj r p).mpr (Or.inl hr)
  have sq : Hᶜ.Adj (f s) (f q) := (adj s q).mpr (Or.inr hs)
  have yr : Hᶜ.Adj (f y) (f r) := (adj y r).mpr (Or.inl hy)
  have rQ : f r ∈ Q := by
    by_contra nQ
    have := (adj r q).mp (h.share (h.stable hp rp) nQ hp hq rp)
    omega
  have sQ : f s ∈ Q := by
    by_contra nQ
    have := (adj s p).mp (h.share (h.stable hq sq) nQ hq hp sq)
    omega
  have py : f p ≠ f y := f.injective.ne fun e => by have := congrArg Fin.val e; omega
  rcases h.swap.outer rQ py rp.symm yr with o | o
  · exact o.2 hp
  · have := (adj y s).mp (h.swap.share o.1 o.2 rQ sQ yr)
    obtain ⟨l, hl⟩ := ho
    omega

/-- An odd hole of the complement, of length at least five, meets `P` at most once. -/
private theorem Matched.antihole (h : Matched H P Q) {k : ℕ} (hk : 5 ≤ k) (ho : Odd k)
    (f : cycleGraph k ↪g Hᶜ) {p q : Fin k} (hp : f p ∈ P) (hq : f q ∈ P) :
    p = q := by
  by_contra ne
  obtain ⟨u, hu⟩ := exists_after p
  obtain ⟨v, hv⟩ := exists_before p
  have adj (u v : Fin k) := (f.map_adj_iff (v := u) (w := v)).trans
    (cycleGraph_adj_iff_val (by omega) u v)
  have lp := p.isLt
  have lq := q.isLt
  have lu := u.isLt
  have lv := v.isLt
  have ne' : p.val ≠ q.val := fun e => ne (Fin.ext e)
  have up : Hᶜ.Adj (f u) (f p) := (adj u p).mpr (Or.inr hu)
  have vp : Hᶜ.Adj (f v) (f p) := (adj v p).mpr (Or.inl hv)
  have uv : f u ≠ f v := f.injective.ne fun e => by have := congrArg Fin.val e; omega
  rcases h.outer hp uv up vp with o | o
  · have := (adj u q).mp (h.share o.1 o.2 hp hq up)
    exact h.antihole_next hk ho f hp hq hu (by omega)
  · have := (adj v q).mp (h.share o.1 o.2 hp hq vp)
    exact h.antihole_next hk ho f (x := v) hq hp (by omega) hv

end Matched

/-- The two new cliques of the smaller graph. -/
private theorem matched_shrink {G : SimpleGraph V} {A B : Set V} {α β : V} {a b m : ℕ} :
    Matched (shrink G A B α β a b m) {w | ∃ i, w = Sum.inr (Sum.inl i)}
      {w | ∃ j, w = Sum.inr (Sum.inr j)} where
  clP := by
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ ne
    exact show i ≠ i' from fun e => ne (by rw [e])
  clQ := by
    rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ ne
    exact show j ≠ j' from fun e => ne (by rw [e])
  homP := by
    rintro (x | i | j) nP nQ _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ e
    · exact show G.Adj x.1 α from e
    · exact (nP ⟨i, rfl⟩).elim
    · exact (nQ ⟨j, rfl⟩).elim
  homQ := by
    rintro (x | i | j) nP nQ _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ e
    · exact show G.Adj x.1 β from e
    · exact (nP ⟨i, rfl⟩).elim
    · exact (nQ ⟨j, rfl⟩).elim
  oneP := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ e e'
    have e₁ : (i : ℕ) = j ∧ (i : ℕ) < m := not_not.mp e
    have e₂ : (i : ℕ) = j' ∧ (i : ℕ) < m := not_not.mp e'
    rw [Fin.ext (e₁.1.symm.trans e₂.1)]
  oneQ := by
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ e e'
    have e₁ : (i : ℕ) = j ∧ (i : ℕ) < m := not_not.mp e
    have e₂ : (i' : ℕ) = j ∧ (i' : ℕ) < m := not_not.mp e'
    rw [Fin.ext (e₁.1.trans e₂.1.symm)]

/-- A hole of length at least five in the replacement graph meets each new clique at most once. -/
private theorem hole_one {G : SimpleGraph V} {A B : Set V} {α β : V} {a b m k : ℕ}
    (f : cycleGraph k ↪g shrink G A B α β a b m) (hk : 5 ≤ k) :
    (∀ p q i i', f p = .inr (.inl i) → f q = .inr (.inl i') → i = i') ∧
      ∀ p q j j', f p = .inr (.inr j) → f q = .inr (.inr j') → j = j' := by
  refine ⟨fun p q i i' hp hq => ?_, fun p q j j' hp hq => ?_⟩
  · have e : p = q := matched_shrink.hole hk f ⟨i, hp⟩ ⟨i', hq⟩
    rw [e, hq] at hp
    exact (Sum.inl_injective (Sum.inr_injective hp)).symm
  · have e : p = q := matched_shrink.swap.hole hk f ⟨j, hp⟩ ⟨j', hq⟩
    rw [e, hq] at hp
    exact (Sum.inr_injective (Sum.inr_injective hp)).symm

/-- An odd antihole of length at least five in the replacement graph meets each new clique at most
once. -/
private theorem antihole_one {G : SimpleGraph V} {A B : Set V} {α β : V} {a b m k : ℕ}
    (f : cycleGraph k ↪g (shrink G A B α β a b m)ᶜ) (hk : 5 ≤ k) (ho : Odd k) :
    (∀ p q i i', f p = .inr (.inl i) → f q = .inr (.inl i') → i = i') ∧
      ∀ p q j j', f p = .inr (.inr j) → f q = .inr (.inr j') → j = j' := by
  refine ⟨fun p q i i' hp hq => ?_, fun p q j j' hp hq => ?_⟩
  · have e : p = q := matched_shrink.antihole hk ho f ⟨i, hp⟩ ⟨i', hq⟩
    rw [e, hq] at hp
    exact (Sum.inl_injective (Sum.inr_injective hp)).symm
  · have e : p = q := matched_shrink.swap.antihole hk ho f ⟨j, hp⟩ ⟨j', hq⟩
    rw [e, hq] at hp
    exact (Sum.inr_injective (Sum.inr_injective hp)).symm

/-- **The replacement is Berge.** In a Berge graph with a proper homogeneous pair, the replacement
with representatives from the two sides is Berge for any clique sizes and matching bound. -/
private theorem ProperPair.berge_shrink (h : ProperPair G A B c d z) (hG : IsBerge G) {α β : V}
    (hα : α ∈ A) (hβ : β ∈ B) (a b m : ℕ) :
    IsBerge (shrink G A B α β a b m) := by
  intro k hk ho
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · obtain ⟨oA, oB⟩ := hole_one f hk
    obtain ⟨φ, inj, adj⟩ := h.pull hα hβ (m := m) (Set.range f)
      (fun i i' ⟨p, hp⟩ ⟨q, hq⟩ => oA p q i i' hp hq)
      (fun j j' ⟨p, hp⟩ ⟨q, hq⟩ => oB p q j j' hp hq)
    refine (hG k hk ho).1.false ⟨⟨φ ∘ f, fun p q e => f.injective (inj ⟨p, rfl⟩ ⟨q, rfl⟩ e)⟩, ?_⟩
    intro p q
    exact (adj _ ⟨p, rfl⟩ _ ⟨q, rfl⟩).trans (f.map_adj_iff (v := p) (w := q))
  · obtain ⟨oA, oB⟩ := antihole_one f hk ho
    obtain ⟨φ, inj, adj⟩ := h.pull hα hβ (m := m) (Set.range f)
      (fun i i' ⟨p, hp⟩ ⟨q, hq⟩ => oA p q i i' hp hq)
      (fun j j' ⟨p, hp⟩ ⟨q, hq⟩ => oB p q j j' hp hq)
    refine (hG k hk ho).2.false ⟨⟨φ ∘ f, fun p q e => f.injective (inj ⟨p, rfl⟩ ⟨q, rfl⟩ e)⟩, ?_⟩
    intro p q
    refine Iff.trans ?_ (f.map_adj_iff (v := p) (w := q))
    change (φ (f p) ≠ φ (f q) ∧ ¬G.Adj (φ (f p)) (φ (f q))) ↔
      f p ≠ f q ∧ ¬(shrink G A B α β a b m).Adj (f p) (f q)
    exact and_congr ⟨fun ne e => ne (congrArg φ e), fun ne e => ne (inj ⟨p, rfl⟩ ⟨q, rfl⟩ e)⟩
      (not_congr (adj _ ⟨p, rfl⟩ _ ⟨q, rfl⟩))

/-- **Palettes on the replacement cliques.** In a finite Berge graph with a proper pair whose sides
are not both cliques, assume all smaller Berge graphs are tight. Colour the outside and assign
palettes of sizes `ω(A)` and `ω(B)` whose overlap is at most `ω(A) + ω(B) - ω(A ∪ B)` and which
avoid colours of the corresponding outside neighbours. -/
private theorem ProperPair.shrink_colouring [Fintype V] (h : ProperPair G A B c d z)
    (hG : IsBerge G) (ih : Smaller V) (ncl : ¬(G.IsClique A ∧ G.IsClique B)) :
    ∃ (col : V → Fin G.cliqueNum) (TA TB : Finset (Fin G.cliqueNum)),
      TA.card = (G.induce A).cliqueNum ∧ TB.card = (G.induce B).cliqueNum ∧
      (TA ∩ TB).card + (G.induce (A ∪ B)).cliqueNum ≤
        (G.induce A).cliqueNum + (G.induce B).cliqueNum ∧
      (∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → G.Adj x y → col x ≠ col y) ∧
      (∀ x, x ∉ A → x ∉ B → (∀ y ∈ A, G.Adj x y) → col x ∉ TA) ∧
      (∀ x, x ∉ A → x ∉ B → (∀ y ∈ B, G.Adj x y) → col x ∉ TB) := by
  classical
  obtain ⟨α, hα, β, hβ, -⟩ := h.edge
  set a := (G.induce A).cliqueNum with ha
  set b := (G.induce B).cliqueNum with hb
  set t := (G.induce (A ∪ B)).cliqueNum with ht
  have tab : t ≤ a + b := cliqueNum_union_le G A B
  have hat : a ≤ t := cliqueNum_induce_mono G Set.subset_union_left
  have hbt : b ≤ t := cliqueNum_induce_mono G Set.subset_union_right
  set m := a + b - t with hm
  let G' := shrink G A B α β a b m
  have berge : IsBerge G' := h.berge_shrink hG hα hβ a b m
  have card : Fintype.card (ShrinkV A B a b) < Fintype.card V := by
    have := h.card_shrink_lt ncl
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨Q', hQ', hcol⟩ := ih card berge
  have le : Q'.card ≤ G.cliqueNum :=
    hQ'.card_le_cliqueNum.trans (h.cliqueNum_shrink hα hβ)
  obtain ⟨C⟩ := hcol.mono le
  let col : V → Fin G.cliqueNum := fun x =>
    if hx : x ∉ A ∧ x ∉ B then C (.inl ⟨x, hx⟩) else C (.inl ⟨c, h.cOut⟩)
  have colO {x} (hx : x ∉ A) (hy : x ∉ B) : col x = C (.inl ⟨x, hx, hy⟩) := dite_eq_left ⟨hx, hy⟩
  let TA : Finset (Fin G.cliqueNum) := Finset.univ.image fun i : Fin a => C (.inr (.inl i))
  let TB : Finset (Fin G.cliqueNum) := Finset.univ.image fun j : Fin b => C (.inr (.inr j))
  have injA : Function.Injective fun i : Fin a => C (.inr (.inl i)) := by
    intro i i' e
    by_contra ne
    exact C.valid (show G'.Adj (.inr (.inl i)) (.inr (.inl i')) from ne) e
  have injB : Function.Injective fun j : Fin b => C (.inr (.inr j)) := by
    intro j j' e
    by_contra ne
    exact C.valid (show G'.Adj (.inr (.inr j)) (.inr (.inr j')) from ne) e
  refine ⟨col, TA, TB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ injA, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ injB, Finset.card_univ, Fintype.card_fin]
  · -- a colour on both cliques sits on a pair `i, i` with `i < m`
    have shared : (TA ∩ TB).card ≤ m := by
      have sub : TA ∩ TB ⊆ (Finset.univ.filter fun i : Fin a => (i : ℕ) < m).image
          fun i => C (.inr (.inl i)) := by
        intro k hk
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).2
        have nadj : ¬G'.Adj (.inr (.inl i)) (.inr (.inr j)) := fun e => C.valid e (hi.trans hj.symm)
        have pair : (i : ℕ) = j ∧ (i : ℕ) < m := not_not.mp nadj
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair.2⟩, hi⟩
      refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
      calc (Finset.univ.filter fun i : Fin a => (i : ℕ) < m).card
          ≤ (Finset.range m).card := Finset.card_le_card_of_injOn (fun i => (i : ℕ))
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun i _ j _ e => Fin.ext e)
        _ = m := Finset.card_range m
    omega
  · intro x y hx hx' hy hy' e
    rw [colO hx hx', colO hy hy']
    exact C.valid (show G'.Adj (.inl ⟨x, hx, hx'⟩) (.inl ⟨y, hy, hy'⟩) from e)
  · intro x hx hx' full q
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp q
    rw [colO hx hx'] at hi
    exact C.valid (show G'.Adj (.inl ⟨x, hx, hx'⟩) (.inr (.inl i)) from full α hα) hi.symm
  · intro x hx hx' full q
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp q
    rw [colO hx hx'] at hj
    exact C.valid (show G'.Adj (.inl ⟨x, hx, hx'⟩) (.inr (.inr j)) from full β hβ) hj.symm

/-- **Step 3: renaming palettes.** Two palettes sharing at least as many colours as two others of
the same sizes can be renamed into them so that the two renamings agree only on equal colours. -/
private theorem rename_palettes {α β : Type*} [DecidableEq α] [DecidableEq β] (b₀ : β)
    (SA SB : Finset α) (TA TB : Finset β) (hA : SA.card = TA.card) (hB : SB.card = TB.card)
    (h : (TA ∩ TB).card ≤ (SA ∩ SB).card) :
    ∃ φA φB : α → β, (∀ s ∈ SA, φA s ∈ TA) ∧ (∀ s ∈ SB, φB s ∈ TB) ∧ Set.InjOn φA SA ∧
      Set.InjOn φB SB ∧ ∀ s ∈ SA, ∀ s' ∈ SB, φA s = φB s' → s = s' := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h
  have hTA : T ⊆ SA := fun x hx => (Finset.mem_inter.mp (hTsub hx)).1
  have hTB : T ⊆ SB := fun x hx => (Finset.mem_inter.mp (hTsub hx)).2
  have c1 : (SA \ T).card = (TA \ TB).card := by
    have u := Finset.card_sdiff_add_card_inter SA T
    have v := Finset.card_sdiff_add_card_inter TA TB
    rw [Finset.inter_eq_right.mpr hTA] at u
    omega
  have c2 : (SB \ T).card = (TB \ TA).card := by
    have u := Finset.card_sdiff_add_card_inter SB T
    have v := Finset.card_sdiff_add_card_inter TB TA
    rw [Finset.inter_eq_right.mpr hTB] at u
    rw [Finset.inter_comm] at v
    omega
  let e0 : T ≃ (TA ∩ TB : Finset β) := Finset.equivOfCardEq hTcard
  let e1 : (SA \ T : Finset α) ≃ (TA \ TB : Finset β) := Finset.equivOfCardEq c1
  let e2 : (SB \ T : Finset α) ≃ (TB \ TA : Finset β) := Finset.equivOfCardEq c2
  let φA : α → β := fun s => if hs : s ∈ T then (e0 ⟨s, hs⟩ : β) else
    if hs' : s ∈ SA \ T then (e1 ⟨s, hs'⟩ : β) else b₀
  let φB : α → β := fun s => if hs : s ∈ T then (e0 ⟨s, hs⟩ : β) else
    if hs' : s ∈ SB \ T then (e2 ⟨s, hs'⟩ : β) else b₀
  have aT {s} (hs : s ∈ T) : φA s = e0 ⟨s, hs⟩ := dite_eq_left hs
  have bT {s} (hs : s ∈ T) : φB s = e0 ⟨s, hs⟩ := dite_eq_left hs
  have aN {s} (hs : s ∈ SA) (h0 : s ∉ T) : φA s = e1 ⟨s, Finset.mem_sdiff.mpr ⟨hs, h0⟩⟩ :=
    (dite_eq_right h0).trans (dite_eq_left _)
  have bN {s} (hs : s ∈ SB) (h0 : s ∉ T) : φB s = e2 ⟨s, Finset.mem_sdiff.mpr ⟨hs, h0⟩⟩ :=
    (dite_eq_right h0).trans (dite_eq_left _)
  have i0 {s s'} (hs : s ∈ T) (hs' : s' ∈ T) (e : (e0 ⟨s, hs⟩ : β) = e0 ⟨s', hs'⟩) : s = s' :=
    congrArg Subtype.val (e0.injective (Subtype.ext e))
  refine ⟨φA, φB, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases h0 : s ∈ T
    · rw [aT h0]; exact (Finset.mem_inter.mp (e0 ⟨s, h0⟩).2).1
    · rw [aN hs h0]; exact (Finset.mem_sdiff.mp (e1 _).2).1
  · intro s hs
    by_cases h0 : s ∈ T
    · rw [bT h0]; exact (Finset.mem_inter.mp (e0 ⟨s, h0⟩).2).2
    · rw [bN hs h0]; exact (Finset.mem_sdiff.mp (e2 _).2).1
  · intro s hs s' hs' e
    by_cases h0 : s ∈ T <;> by_cases h0' : s' ∈ T
    · rw [aT h0, aT h0'] at e; exact i0 h0 h0' e
    · rw [aT h0, aN hs' h0'] at e
      have m := (e0 ⟨s, h0⟩).2
      rw [e] at m
      exact absurd (Finset.mem_inter.mp m).2 (Finset.mem_sdiff.mp (e1 _).2).2
    · rw [aN hs h0, aT h0'] at e
      have m := (e0 ⟨s', h0'⟩).2
      rw [← e] at m
      exact absurd (Finset.mem_inter.mp m).2 (Finset.mem_sdiff.mp (e1 _).2).2
    · rw [aN hs h0, aN hs' h0'] at e
      exact congrArg Subtype.val (e1.injective (Subtype.ext e))
  · intro s hs s' hs' e
    by_cases h0 : s ∈ T <;> by_cases h0' : s' ∈ T
    · rw [bT h0, bT h0'] at e; exact i0 h0 h0' e
    · rw [bT h0, bN hs' h0'] at e
      have m := (e0 ⟨s, h0⟩).2
      rw [e] at m
      exact absurd (Finset.mem_inter.mp m).1 (Finset.mem_sdiff.mp (e2 _).2).2
    · rw [bN hs h0, bT h0'] at e
      have m := (e0 ⟨s', h0'⟩).2
      rw [← e] at m
      exact absurd (Finset.mem_inter.mp m).1 (Finset.mem_sdiff.mp (e2 _).2).2
    · rw [bN hs h0, bN hs' h0'] at e
      exact congrArg Subtype.val (e2.injective (Subtype.ext e))
  · intro s hs s' hs' e
    by_cases h0 : s ∈ T <;> by_cases h0' : s' ∈ T
    · rw [aT h0, bT h0'] at e; exact i0 h0 h0' e
    · rw [aT h0, bN hs' h0'] at e
      have m := (e0 ⟨s, h0⟩).2
      rw [e] at m
      exact absurd (Finset.mem_inter.mp m).1 (Finset.mem_sdiff.mp (e2 _).2).2
    · rw [aN hs h0, bT h0'] at e
      have m := (e0 ⟨s', h0'⟩).2
      rw [← e] at m
      exact absurd (Finset.mem_inter.mp m).2 (Finset.mem_sdiff.mp (e1 _).2).2
    · rw [aN hs h0, bN hs' h0'] at e
      have m := (e2 ⟨s', Finset.mem_sdiff.mpr ⟨hs', h0'⟩⟩).2
      rw [← e] at m
      exact absurd (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp (e1 _).2).2

/-- A finite Berge graph with a proper pair whose sides are not both cliques is tight if its proper
induced subgraphs are perfect and smaller Berge graphs are tight. -/
private theorem ProperPair.tight_core [Fintype V] (h : ProperPair G A B c d z) (hG : IsBerge G)
    (hp : ProperPerfect G) (ih : Smaller V) (ncl : ¬(G.IsClique A ∧ G.IsClique B)) :
    Tight G := by
  classical
  obtain ⟨κ, SA, SB, hSA, hSB, hm, κA, κB, κp⟩ := h.palettes hp
  obtain ⟨col, TA, TB, hTA, hTB, hT, colp, colA, colB⟩ := h.shrink_colouring hG ih ncl
  obtain ⟨φA, φB, mA, mB, iA, iB, agree⟩ := rename_palettes (col c) SA SB TA TB
    (hSA.trans hTA.symm) (hSB.trans hTB.symm) (by omega)
  let f : V → Fin G.cliqueNum := fun x =>
    if x ∈ A then φA (κ x) else if x ∈ B then φB (κ x) else col x
  have fA {x} (hx : x ∈ A) : f x = φA (κ x) := ite_eq_left hx
  have fB {x} (hx : x ∈ B) : f x = φB (κ x) :=
    (ite_eq_right (Set.disjoint_right.mp h.disj hx)).trans (ite_eq_left hx)
  have fO {x} (hA : x ∉ A) (hB : x ∉ B) : f x = col x := (ite_eq_right hA).trans (ite_eq_right hB)
  have onA {x y} (hx : x ∉ A) (hB : x ∉ B) (hy : y ∈ A) (e : G.Adj x y) : ∀ w ∈ A, G.Adj x w :=
    (h.homA x hx hB).resolve_right fun n => n y hy e
  have onB {x y} (hx : x ∉ A) (hB : x ∉ B) (hy : y ∈ B) (e : G.Adj x y) : ∀ w ∈ B, G.Adj x w :=
    (h.homB x hx hB).resolve_right fun n => n y hy e
  have proper : ∀ x y, G.Adj x y → f x ≠ f y := by
    intro x y e
    by_cases xA : x ∈ A
    · by_cases yA : y ∈ A
      · rw [fA xA, fA yA]
        exact fun q => κp x (Or.inl xA) y (Or.inl yA) e (iA (κA x xA) (κA y yA) q)
      by_cases yB : y ∈ B
      · rw [fA xA, fB yB]
        exact fun q => κp x (Or.inl xA) y (Or.inr yB) e (agree _ (κA x xA) _ (κB y yB) q)
      · rw [fA xA, fO yA yB]
        exact fun q => colA y yA yB (onA yA yB xA e.symm) (q ▸ mA _ (κA x xA))
    by_cases xB : x ∈ B
    · by_cases yA : y ∈ A
      · rw [fB xB, fA yA]
        exact fun q => κp x (Or.inr xB) y (Or.inl yA) e (agree _ (κA y yA) _ (κB x xB) q.symm).symm
      by_cases yB : y ∈ B
      · rw [fB xB, fB yB]
        exact fun q => κp x (Or.inr xB) y (Or.inr yB) e (iB (κB x xB) (κB y yB) q)
      · rw [fB xB, fO yA yB]
        exact fun q => colB y yA yB (onB yA yB xB e.symm) (q ▸ mB _ (κB x xB))
    by_cases yA : y ∈ A
    · rw [fO xA xB, fA yA]
      exact fun q => colA x xA xB (onA xA xB yA e) (q.symm ▸ mA _ (κA y yA))
    by_cases yB : y ∈ B
    · rw [fO xA xB, fB yB]
      exact fun q => colB x xA xB (onB xA xB yB e) (q.symm ▸ mB _ (κB y yB))
    · rw [fO xA xB, fO yA yB]
      exact colp x y xA xB yA yB e
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  refine ⟨Q, hQ.isClique, ?_⟩
  rw [hQ.card_eq]
  exact ⟨Coloring.mk f fun e => proper _ _ e⟩

/-- **Proper homogeneous pairs.** A finite Berge graph with a `ProperPair` is tight provided that
every proper induced subgraph is perfect and every Berge graph with fewer vertices is tight. This is
the induction form used here in place of the M-join obstruction cited in §1 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(§1)][chudnovsky2006strong]. -/
theorem ProperPair.tight [Fintype V] (h : ProperPair G A B c d z) (hG : IsBerge G)
    (hp : ProperPerfect G) (ih : Smaller V) : Tight G := by
  by_cases cl : G.IsClique A ∧ G.IsClique B
  · have ncl : ¬(Gᶜ.IsClique A ∧ Gᶜ.IsClique B) := by
      rintro ⟨kA, kB⟩
      obtain ⟨x, hx, y, hy, e⟩ := h.edge
      obtain ⟨x', hx', y', hy', n⟩ := h.nonedge
      have xx : x = x' := by
        by_contra ne
        exact (kA hx hx' ne).2 (cl.1 hx hx' ne)
      have yy : y = y' := by
        by_contra ne
        exact (kB hy hy' ne).2 (cl.2 hy hy' ne)
      subst xx yy
      exact n e
    have t' := h.compl.tight_core hG.compl hp.compl ih ncl
    exact tight_of_perfect
      ((lovasz_weak_perfect_graph_general G).mpr (hp.compl.perfect_of_tight t'))
  · exact h.tight_core hG hp ih cl

end SimpleGraph.Berge
