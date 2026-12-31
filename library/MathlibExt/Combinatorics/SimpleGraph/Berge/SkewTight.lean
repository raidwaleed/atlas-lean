/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Outcomes
public import MathlibExt.Combinatorics.SimpleGraph.Berge.SkewPartition

/-! # Balanced skew partitions do not block perfection

Let a finite Berge graph have a balanced skew partition, let all its proper induced subgraphs be
perfect, and let all smaller Berge graphs be tight, so that the clique number is enough colours. We
show that the graph is tight too. So a smallest imperfect Berge graph has no balanced skew partition
(4.8 and 4.9 of the reference). This says nothing about other minimal imperfect graphs.

If one of the parts of the partition has a single vertex, the graph or its complement has a star
cutset. Otherwise we cut the graph along the separator and add to each side a new vertex, a marker,
that is adjacent to one half of the separator. Balance makes sure that the two marked graphs are
Berge. They are smaller than the given graph, and their colourings can be fitted together.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (§4,
  argument for 4.8 and 4.9)][chudnovsky2006strong]
-/

@[expose] public section

universe u

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
  (IsPerfect lovasz_weak_perfect_graph_general)

section Skew

variable {V : Type u} {G : SimpleGraph V}

/-- A clique bound on a set of vertices. -/
private def Cap (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∀ Q : Finset V, (Q : Set V) ⊆ S → G.IsClique Q → Q.card ≤ k

/-- **A part with a marker.** The set `B` is contained in `S`, and `S` omits at least two vertices.
Choose one of the omitted vertices as a marker: keep the graph induced on `S` and join the marker to
exactly the members of `B`. The resulting graph is Berge. -/
def Marked (G : SimpleGraph V) (B S : Set V) : Prop :=
  B ⊆ S ∧ ∃ (z : V) (H : SimpleGraph V), z ∉ S ∧ insert z S ≠ Set.univ ∧
    IsBerge (H.induce (insert z S)) ∧
    (∀ x ∈ S, ∀ y ∈ S, H.Adj x y ↔ G.Adj x y) ∧ (∀ x ∈ S, H.Adj x z ↔ x ∈ B)

/-- **Marked split.** Two sets `S` and `T` cover the vertices. No edge joins `S \ T` to `T \ S`.
Their intersection splits into two nonempty parts, `B` and the rest, with all edges between them.
Each of `S` and `T` omits at least two vertices, and adding a marker adjacent precisely to `B`
makes a Berge graph on each side (`Marked`). -/
def MarkedSplit (G : SimpleGraph V) : Prop :=
  ∃ B S T : Set V, B.Nonempty ∧ ((S ∩ T) \ B).Nonempty ∧ Marked G B S ∧ Marked G B T ∧
    (∀ x ∈ S ∩ T, x ∉ B → ∀ y ∈ B, G.Adj x y) ∧
    ∀ x y, x ∉ S → y ∉ T → x ≠ y ∧ ¬G.Adj x y

variable {d k : ℕ} {A B S T : Set V}

private theorem Cap.induced (h : Cap G S k) : (G.induce S).cliqueNum ≤ k := by
  obtain ⟨Q, hQ⟩ := (G.induce S).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hQ
  rw [← hQ.card_eq]
  refine h _ ?_ hQ.isClique
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
  exact y.property

private theorem Cap.extend {x : V} (h : Cap G S k) (Q : Finset V) (hx : x ∈ Q)
    (hs : ∀ y ∈ Q, y ≠ x → y ∈ S) (hQ : G.IsClique Q) : Q.card ≤ k + 1 := by
  classical
  have hle : (Q.erase x).card ≤ k := h _ (fun y hy => hs y (Finset.mem_of_mem_erase hy)
    (Finset.ne_of_mem_erase hy)) (hQ.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  rw [Finset.card_erase_of_mem hx] at hle
  omega

variable [Fintype V]

private theorem Marked.separate (hm : Marked G B S) (ih : Smaller V) (hb : Cap G B d)
    (hs : Cap G S (d + k)) :
    ∃ U : Set V, B ⊆ U ∧ U ⊆ S ∧ Cap G U d ∧ Cap G (S \ U) k := by
  classical
  obtain ⟨hbs, z, H, hzs, hsmall, hg, he, hz⟩ := hm
  suffices sep : ∀ (n : ℕ) (R : Set V), B ⊆ R → R ⊆ S → Cap G R (d + n) →
      ∃ U : Set V, B ⊆ U ∧ U ⊆ R ∧ Cap G U d ∧ Cap G (R \ U) n from
    sep k S hbs (Set.Subset.refl _) hs
  intro n
  induction n with
  | zero =>
    intro R hbr _ hr
    refine ⟨R, hbr, Set.Subset.refl _, hr, fun Q hQ _ => ?_⟩
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx =>
      (hQ hx).2 (hQ hx).1) |>.le
  | succ n rec =>
    intro R hbr hrs hr
    let W := insert z R
    have hzW : z ∈ W := Set.mem_insert _ _
    have hws : W ⊆ insert z S := Set.insert_subset_insert hrs
    have out {x : V} (hx : x ∈ W) (hne : x ≠ z) : x ∈ R :=
      (Set.mem_insert_iff.mp hx).resolve_left hne
    have ht : Tight (H.induce W) := by
      apply ih
      · obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hsmall
        exact Fintype.card_subtype_lt (p := fun x => x ∈ W) (x := x) fun h => hx (hws h)
      · exact hg.of_embedding (H.induceHomOfLE hws)
    have hcap : Cap H W (d + n + 1) := by
      intro Q hQ hc
      by_cases h : z ∈ Q
      · have hh : Cap H B d := fun K hk hcl => hb K hk fun {x} hx {y} hy hxy =>
          (he x (hbs (hk hx)) y (hbs (hk hy))).mp (hcl hx hy hxy)
        apply le_trans (hh.extend Q h _ hc) (by omega)
        exact fun y hy hne => (hz y (hrs (out (hQ hy) hne))).mp (hc hy h hne)
      · have sub : (Q : Set V) ⊆ R := fun x hx => out (hQ hx) (fun e => h (e ▸ hx))
        exact hr Q sub fun {x} hx {y} hy hxy =>
          (he x (hrs (sub hx)) y (hrs (sub hy))).mp (hc hx hy hxy)
    obtain ⟨C⟩ := (chromaticNumber_le_iff_colorable.mp (Tight.iff_eq.mp ht).le).mono hcap.induced
    let c := C ⟨z, hzW⟩
    let p (x : V) := if hx : x ∈ W then C ⟨x, hx⟩ else c
    have hp {x : V} (hx : x ∈ W) : p x = C ⟨x, hx⟩ := by simp [p, hx]
    have valid {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y) : p x ≠ p y := by
      rw [hp (Set.mem_insert_of_mem _ hx), hp (Set.mem_insert_of_mem _ hy)]
      exact C.valid ((he x (hrs hx) y (hrs hy)).mpr hxy)
    let R' := {x | x ∈ R ∧ p x ≠ c}
    have hb' : B ⊆ R' := by
      intro x hx
      refine ⟨hbr hx, ?_⟩
      rw [hp (Set.mem_insert_of_mem _ (hbr hx))]
      exact C.valid (w := ⟨z, hzW⟩) ((hz x (hbs hx)).mpr hx)
    have hr' : Cap G R' (d + n) := by
      intro Q hQ hc
      have inj : Set.InjOn p Q := fun {x} hx {y} hy e => by_contra fun h =>
        valid (hQ hx).1 (hQ hy).1 (hc hx hy h) e
      have sub : Q.image p ⊆ Finset.univ.erase c := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_erase.mpr ⟨(hQ hx).2, Finset.mem_univ _⟩
      simpa [Finset.card_image_iff.mpr inj] using Finset.card_le_card sub
    obtain ⟨U, hu, hus, hdu, hrest⟩ := rec R' hb' (fun _ hx => hrs hx.1) hr'
    refine ⟨U, hu, fun _ hx => (hus hx).1, hdu, ?_⟩
    intro Q hQ hc
    by_cases h : ∃ x ∈ Q, p x = c
    · obtain ⟨x, hx, ex⟩ := h
      apply hrest.extend Q hx _ hc
      exact fun y hy hne => ⟨⟨(hQ hy).1, ex ▸ valid (hQ hy).1 (hQ hx).1 (hc hy hx hne)⟩,
        (hQ hy).2⟩
    · exact (hrest Q (fun x hx => ⟨⟨(hQ hx).1, fun e => h ⟨x, hx, e⟩⟩, (hQ hx).2⟩) hc).trans
        n.le_succ

/-- **Colouring a marked split.** A finite graph admitting a marked split is tight if all proper
induced subgraphs are perfect and all smaller Berge graphs are tight. The Berge condition is on the
two marked extensions, not on the original graph. -/
theorem MarkedSplit.tight (h : MarkedSplit G) (hp : ProperPerfect G) (ih : Smaller V) :
    Tight G := by
  classical
  obtain ⟨B, S, T, hB, ⟨z, ⟨hzS, hzT⟩, hzb⟩, ms, mt, hjoin, hsep⟩ := h
  obtain ⟨K, hkb, hcl, -, hmax⟩ := max_port_clique G B hB
  let r := G.cliqueNum - K.card
  have eq : K.card + r = G.cliqueNum := Nat.add_sub_of_le hcl.card_le_cliqueNum
  have cap (R : Set V) : Cap G R (K.card + r) := by
    rw [eq]
    exact fun _ _ hq => hq.card_le_cliqueNum
  obtain ⟨U, ibu, ius, hu, hur⟩ := ms.separate ih hmax (cap S)
  obtain ⟨W, ibw, iwt, hw, hwr⟩ := mt.separate ih hmax (cap T)
  have ex {R : Set V} (hr : Cap G R K.card) (hbr : B ⊆ R) {x : V} (hx : x ∈ R)
      (hxst : x ∈ S ∩ T) : x ∈ B := by
    by_contra hn
    have nx : x ∉ K := fun hxk => hn (hkb hxk)
    have c : G.IsClique (↑(insert x K : Finset V) : Set V) := by
      rw [Finset.coe_insert, isClique_insert]
      exact ⟨hcl, fun y hy _ => hjoin x hxst hn y (hkb hy)⟩
    have hl := hr _ (show (↑(insert x K : Finset V) : Set V) ⊆ R by
      rw [Finset.coe_insert]; exact Set.insert_subset hx (hkb.trans hbr)) c
    rw [Finset.card_insert_of_notMem nx] at hl
    omega
  let L := U ∪ W
  have hne : L ≠ Set.univ := by
    intro he
    rcases (show z ∈ L from he.symm ▸ Set.mem_univ z) with hu' | hw'
    · exact hzb (ex hu ibu hu' ⟨hzS, hzT⟩)
    · exact hzb (ex hw ibw hw' ⟨hzS, hzT⟩)
  have hne' : Lᶜ ≠ Set.univ := by
    obtain ⟨x, hx⟩ := hB
    exact fun he => (show x ∈ Lᶜ from he.symm ▸ Set.mem_univ x) (Or.inl (ibu hx))
  have sides (Q : Finset V) (hq : G.IsClique Q) : (Q : Set V) ⊆ S ∨ (Q : Set V) ⊆ T := by
    by_cases hs : (Q : Set V) ⊆ S
    · exact Or.inl hs
    obtain ⟨x, hx, hxs⟩ := Set.not_subset.mp hs
    right
    intro y hy
    by_contra hyt
    obtain ⟨hne, hna⟩ := hsep x y hxs hyt
    exact hna (hq hx hy hne)
  have cl : Cap G L K.card := by
    intro Q hl hq
    rcases sides Q hq with hs | ht
    · apply hu Q _ hq
      intro x hx
      exact (hl hx).elim id (fun h' => ibu (ex hw ibw h' ⟨hs hx, iwt h'⟩))
    · apply hw Q _ hq
      intro x hx
      exact (hl hx).elim (fun h' => ibw (ex hu ibu h' ⟨ius h', ht hx⟩)) id
  have cr : Cap G Lᶜ r := by
    intro Q hl hq
    rcases sides Q hq with hs | ht
    · exact hur Q (fun _ hx => ⟨hs hx, fun e => hl hx (Or.inl e)⟩) hq
    · exact hwr Q (fun _ hx => ⟨ht hx, fun e => hl hx (Or.inr e)⟩) hq
  have col {A : Set V} {n : ℕ} (hne : A ≠ Set.univ) (hc : Cap G A n) :
      (G.induce A).Colorable n := by
    have ht := tight_of_perfect (hp A hne)
    exact (chromaticNumber_le_iff_colorable.mp (Tight.iff_eq.mp ht).le).mono hc.induced
  obtain ⟨C⟩ := col hne cl
  obtain ⟨D⟩ := col hne' cr
  let f (x : V) : Fin K.card ⊕ Fin r :=
    if h : x ∈ L then .inl (C ⟨x, h⟩) else .inr (D ⟨x, h⟩)
  have H : G.Coloring (Fin K.card ⊕ Fin r) := by
    refine Coloring.mk f ?_
    intro x y hxy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · simpa [f, hx, hy] using C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
    · simp [f, hx, hy]
    · simp [f, hx, hy]
    · simpa [f, hx, hy] using D.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
  exact Tight.iff_eq.mpr (le_antisymm (by simpa [eq] using H.colorable.chromaticNumber_le)
    cliqueNum_le_chromaticNumber)

end Skew

/-- A balanced skew partition in which each of the two separated parts outside the separator has at
least two vertices. Balance requires even length for induced paths of length at least two through
the outside between separator vertices, and for the corresponding antipaths through the separator
between outside vertices. -/
def BalancedSkew {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A₁ A₂ C₁ C₂ : Set V,
    (∃ a b, a ∈ A₁ ∧ b ∈ A₁ ∧ a ≠ b) ∧ (∃ a b, a ∈ A₂ ∧ b ∈ A₂ ∧ a ≠ b) ∧
    C₁.Nonempty ∧ C₂.Nonempty ∧ (∀ x, x ∈ A₁ ∨ x ∈ A₂ ∨ x ∈ C₁ ∨ x ∈ C₂) ∧
    Disjoint A₁ A₂ ∧ Disjoint A₁ (C₁ ∪ C₂) ∧ Disjoint A₂ (C₁ ∪ C₂) ∧ Disjoint C₁ C₂ ∧
    (∀ x ∈ A₁, ∀ y ∈ A₂, ¬G.Adj x y) ∧ (∀ x ∈ C₁, ∀ y ∈ C₂, G.Adj x y) ∧
    (∀ (k : ℕ) (f : pathGraph (k + 1) ↪g G), 2 ≤ k → f 0 ∈ C₁ ∪ C₂ →
      f (Fin.last k) ∈ C₁ ∪ C₂ →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ A₁ ∪ A₂) → Even k) ∧
    ∀ (k : ℕ) (f : pathGraph (k + 1) ↪g Gᶜ), 2 ≤ k → f 0 ∈ A₁ ∪ A₂ →
      f (Fin.last k) ∈ A₁ ∪ A₂ →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ C₁ ∪ C₂) → Even k

/-- Deleting a vertex from an induced cycle leaves an induced path. The deleted vertex is adjacent
to the two ends of this path and to none of its other vertices. -/
private theorem cycle_delete {W : Type*} {H : SimpleGraph W} {m : ℕ} (f : cycleGraph (m + 2) ↪g H)
    (c : Fin (m + 2)) : ∃ g : pathGraph (m + 1) ↪g H, (∀ i, ∃ j, j ≠ c ∧ f j = g i) ∧
      ∀ i, H.Adj (g i) (f c) ↔ i.val = 0 ∨ i.val = m := by
  have val (a b : Fin (m + 2)) : (a - b).val = 1 ↔ a.val = b.val + 1 ∨ a.val + (m + 1) = b.val := by
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.val_sub]
    rcases Nat.lt_or_ge a.val b.val with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show m + 2 - b.val + a.val = (a.val - b.val) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  have adj (a b : Fin (m + 2)) : H.Adj (f (a + c)) (f (b + c)) ↔
      (a.val = b.val + 1 ∨ a.val + (m + 1) = b.val) ∨
        (b.val = a.val + 1 ∨ b.val + (m + 1) = a.val) := by
    rw [f.map_adj_iff, cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      val, val]
  refine ⟨⟨⟨fun i => f (i.succ + c), ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun i j e => Fin.succ_injective _ (add_right_cancel (f.injective e))
  · intro i j
    change H.Adj (f (i.succ + c)) (f (j.succ + c)) ↔ _
    rw [adj, pathGraph_adj, Fin.val_succ, Fin.val_succ]
    omega
  · exact fun i => ⟨i.succ + c, fun e => Fin.succ_ne_zero i (add_eq_right.mp e), rfl⟩
  · intro i
    change H.Adj (f (i.succ + c)) (f c) ↔ _
    have h := adj i.succ 0
    rw [zero_add] at h
    rw [h, Fin.val_succ, Fin.val_zero]
    omega

/-- In a Berge graph, let `C` be complete to `D`. Suppose that the number of edges is even for every
induced path with at least two edges, ends in `C` and interior in `A`, and for every induced
antipath with at least two edges, ends in `A` and interior in `C`. If `z` lies outside `A ∪ C ∪ D`
and is not the only such vertex, then this union is marked along `C`: a new vertex attached exactly
to `C` creates no odd hole and no odd antihole. -/
private theorem marked_side {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) {A C D : Set V} {z : V}
    (hz : z ∉ A ∪ (C ∪ D)) (hn : insert z (A ∪ (C ∪ D)) ≠ Set.univ)
    (hj : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y)
    (hp : ∀ (k : ℕ) (f : pathGraph (k + 1) ↪g G), 2 ≤ k → f 0 ∈ C → f (Fin.last k) ∈ C →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ A) → Even k)
    (hq : ∀ (k : ℕ) (f : pathGraph (k + 1) ↪g Gᶜ), 2 ≤ k → f 0 ∈ A → f (Fin.last k) ∈ A →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ C) → Even k) :
    Marked G C (A ∪ (C ∪ D)) := by
  set S := A ∪ (C ∪ D)
  have hCS : C ⊆ S := fun x hx => Or.inr (Or.inl hx)
  have ne {x : V} (hx : x ∈ S) : x ≠ z := fun e => hz (e ▸ hx)
  let H : SimpleGraph V :=
    { Adj := fun x y => (x ≠ z ∧ y ≠ z ∧ G.Adj x y) ∨ (x = z ∧ y ∈ C) ∨ (y = z ∧ x ∈ C)
      symm := ⟨by
        rintro x y (⟨hx, hy, h⟩ | h | h)
        · exact Or.inl ⟨hy, hx, h.symm⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨by
        rintro x (⟨-, -, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact h.ne rfl
        · exact hz (hCS h)
        · exact hz (hCS h)⟩ }
  have he : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y ↔ G.Adj x y := by
    intro x hx y hy
    simp [H, ne hx, ne hy]
  have hc : ∀ x ∈ S, H.Adj x z ↔ x ∈ C := by
    intro x hx
    simp [H, ne hx]
  refine ⟨hCS, z, H, hz, hn, ?_, he, hc⟩
  intro k hk ho
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hodd : ¬Even m := by
    rw [Nat.not_even_iff_odd]
    rw [Nat.odd_iff] at ho ⊢
    omega
  have path {K : SimpleGraph V} (f : cycleGraph (m + 2) ↪g K) (hf : ∀ i, f i ∈ insert z S)
      (c : Fin (m + 2)) (e : f c = z) : ∃ g : pathGraph (m + 1) ↪g K, (∀ i, g i ∈ S) ∧
        ∀ i, K.Adj (g i) z ↔ i.val = 0 ∨ i.val = m := by
    obtain ⟨g, hg, ha⟩ := cycle_delete f c
    rw [e] at ha
    refine ⟨g, fun i => ?_, ha⟩
    obtain ⟨j, hj, h⟩ := hg i
    exact h ▸ (hf j).resolve_left fun h' => hj (f.injective (h'.trans e.symm))
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · let f' : cycleGraph (m + 2) ↪g H := (Embedding.induce _).comp f
    have hf (i) : f' i ∈ insert z S := (f i).property
    by_cases h : ∃ c, f' c = z
    · obtain ⟨c, e⟩ := h
      obtain ⟨g, hg, ha⟩ := path f' hf c e
      let p : pathGraph (m + 1) ↪g G :=
        ⟨g.toEmbedding, fun {i j} => (he _ (hg i) _ (hg j)).symm.trans g.map_rel_iff⟩
      have hC (i) : p i ∈ C ↔ i.val = 0 ∨ i.val = m := (hc _ (hg i)).symm.trans (ha i)
      have h₀ : p 0 ∈ C := (hC 0).mpr (Or.inl rfl)
      have h₁ : p (Fin.last m) ∈ C := (hC _).mpr (Or.inr rfl)
      refine hodd (hp m p (by omega) h₀ h₁ fun i hi hi' => ?_)
      rcases (show p i ∈ S from hg i) with h | h | h
      · exact h
      · have := (hC i).mp h
        omega
      · have a₀ := pathGraph_adj.mp (p.map_adj_iff.mp (hj _ h₀ _ h))
        have a₁ := pathGraph_adj.mp (p.map_adj_iff.mp (hj _ h₁ _ h))
        simp only [Fin.val_zero, Fin.val_last] at a₀ a₁
        omega
    · push Not at h
      have fS (i) : f' i ∈ S := (hf i).resolve_left (h i)
      exact (hG _ hk ho).1.false
        ⟨f'.toEmbedding, fun {i j} => (he _ (fS i) _ (fS j)).symm.trans f'.map_rel_iff⟩
  · let f' : cycleGraph (m + 2) ↪g Hᶜ :=
      (Embedding.complEquiv (Embedding.induce (insert z S))).comp f
    have hf (i) : f' i ∈ insert z S := (f i).property
    have he' : ∀ x ∈ S, ∀ y ∈ S, Hᶜ.Adj x y ↔ Gᶜ.Adj x y := by
      intro x hx y hy
      rw [compl_adj, compl_adj, he x hx y hy]
    by_cases h : ∃ c, f' c = z
    · obtain ⟨c, e⟩ := h
      obtain ⟨g, hg, ha⟩ := path f' hf c e
      let p : pathGraph (m + 1) ↪g Gᶜ :=
        ⟨g.toEmbedding, fun {i j} => (he' _ (hg i) _ (hg j)).symm.trans g.map_rel_iff⟩
      have hC (i) : p i ∉ C ↔ i.val = 0 ∨ i.val = m := by
        rw [← ha i, compl_adj, hc _ (hg i)]
        exact (and_iff_right (ne (hg i))).symm
      have mid (i : Fin (m + 1)) (hi : 0 < i.val) (hi' : i.val < m) : p i ∈ C := by
        by_contra hh
        have := (hC i).mp hh
        omega
      have fin (i j : Fin (m + 1)) (hi : i.val = 0 ∨ i.val = m) (hj₀ : 0 < j.val)
          (hj₁ : j.val < m) (hij : (pathGraph (m + 1)).Adj i j) : p i ∈ A := by
        rcases (show p i ∈ S from hg i) with h | h | h
        · exact h
        · exact ((hC i).mpr hi h).elim
        · exact ((p.map_adj_iff.mpr hij).2 (hj _ (mid j hj₀ hj₁) _ h).symm).elim
      refine hodd (hq m p (by omega) ?_ ?_ mid)
      · exact fin 0 ⟨1, by omega⟩ (Or.inl rfl) Nat.one_pos (by change 1 < m; omega)
          (pathGraph_adj.mpr (Or.inl rfl))
      · exact fin (Fin.last m) ⟨m - 1, by omega⟩ (Or.inr rfl) (by change 0 < m - 1; omega)
          (by change m - 1 < m; omega) (pathGraph_adj.mpr (Or.inr (by
            change m - 1 + 1 = m
            omega)))
    · push Not at h
      have fS (i) : f' i ∈ S := (hf i).resolve_left (h i)
      exact (hG _ hk ho).2.false
        ⟨f'.toEmbedding, fun {i j} => (he' _ (fS i) _ (fS j)).symm.trans f'.map_rel_iff⟩

/-- A Berge graph with a balanced skew partition whose two separated parts each have at least two
vertices admits a marked split. -/
theorem BalancedSkew.marked {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    (h : BalancedSkew G) : MarkedSplit G := by
  obtain ⟨A₁, A₂, C₁, C₂, ⟨a, a', ha, ha', hne⟩, ⟨b, b', hb, hb', hne'⟩, hC₁, hC₂, hall, hA, hA₁,
    hA₂, hC, hsep, hj, hp, hq⟩ := h
  have out₁ {x : V} (hx : x ∈ A₂) : x ∉ A₁ ∪ (C₁ ∪ C₂) := fun h =>
    h.elim (fun h => Set.disjoint_left.mp hA h hx) (Set.disjoint_left.mp hA₂ hx)
  have out₂ {x : V} (hx : x ∈ A₁) : x ∉ A₂ ∪ (C₁ ∪ C₂) := fun h =>
    h.elim (Set.disjoint_left.mp hA hx) (Set.disjoint_left.mp hA₁ hx)
  have small {S : Set V} {x y : V} (hy : y ∉ S) (hxy : x ≠ y) : insert x S ≠ Set.univ := by
    intro e
    exact (show y ∈ insert x S from e ▸ Set.mem_univ y).elim (fun h => hxy h.symm) hy
  have common {x : V} (hx : x ∈ (A₁ ∪ (C₁ ∪ C₂)) ∩ (A₂ ∪ (C₁ ∪ C₂))) : x ∈ C₁ ∪ C₂ :=
    hx.1.elim (fun h => (out₂ h hx.2).elim) id
  refine ⟨C₁, A₁ ∪ (C₁ ∪ C₂), A₂ ∪ (C₁ ∪ C₂), hC₁, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hC₂
    exact ⟨c, ⟨Or.inr (Or.inr hc), Or.inr (Or.inr hc)⟩, fun h => Set.disjoint_left.mp hC h hc⟩
  · exact marked_side hG (out₁ hb) (small (out₁ hb') hne') hj
      (fun k f hk h₀ h₁ hi => hp k f hk (Or.inl h₀) (Or.inl h₁) fun i h h' => Or.inl (hi i h h'))
      (fun k f hk h₀ h₁ hi => hq k f hk (Or.inl h₀) (Or.inl h₁) fun i h h' => Or.inl (hi i h h'))
  · exact marked_side hG (out₂ ha) (small (out₂ ha') hne) hj
      (fun k f hk h₀ h₁ hi => hp k f hk (Or.inl h₀) (Or.inl h₁) fun i h h' => Or.inr (hi i h h'))
      (fun k f hk h₀ h₁ hi => hq k f hk (Or.inr h₀) (Or.inr h₁) fun i h h' => Or.inl (hi i h h'))
  · exact fun x hx hx' y hy => (hj y hy x ((common hx).resolve_left hx')).symm
  · intro x y hx hy
    have hx' : x ∈ A₂ := by
      rcases hall x with h | h | h
      · exact (hx (Or.inl h)).elim
      · exact h
      · exact (hx (Or.inr h)).elim
    have hy' : y ∈ A₁ := by
      rcases hall y with h | h | h
      · exact h
      · exact (hy (Or.inl h)).elim
      · exact (hy (Or.inr h)).elim
    exact ⟨fun e => Set.disjoint_left.mp hA hy' (e ▸ hx'), fun e => hsep y hy' x hx' e.symm⟩

/-- A balanced skew partition yields a star cutset or a `BalancedSkew` partition in the graph or its
complement. In `BalancedSkew` the two separated parts each have at least two vertices. -/
theorem HasBalancedSkewPartition.split {V : Type*} {G : SimpleGraph V}
    (h : HasBalancedSkewPartition G) :
    StarSplit G ∨ BalancedSkew G ∨ BalancedSkew Gᶜ := by
  obtain ⟨A₁, A₂, C₁, C₂, p, b⟩ := h
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hcov, d12, d1C, d2C, hA, hC⟩ := p
  obtain ⟨hpath, hanti⟩ := balancedPair_iff.mp b
  have dC : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun x hx hx' => (hC x hx x hx').ne rfl
  have n12 : ∀ x ∈ A₁, x ∉ A₂ := fun x hx => Set.disjoint_left.mp d12 hx
  have n1C : ∀ x ∈ A₁, x ∉ C₁ ∪ C₂ := fun x hx => Set.disjoint_left.mp d1C hx
  have n2C : ∀ x ∈ A₂, x ∉ C₁ ∪ C₂ := fun x hx => Set.disjoint_left.mp d2C hx
  have star (v : V) (hv : v ∈ C₁ ∪ C₂) (hadj : ∀ x ∈ C₁ ∪ C₂, x ≠ v → G.Adj x v) :
      StarSplit G := by
    refine ⟨A₁ ∪ (C₁ ∪ C₂), A₂ ∪ (C₁ ∪ C₂), v, ?_, ?_, Or.inr hv, Or.inr hv, ?_, ?_⟩
    · intro e
      rcases (show a₂ ∈ A₁ ∪ (C₁ ∪ C₂) from e ▸ Set.mem_univ a₂) with h | h
      · exact n12 a₂ h ha₂
      · exact n2C a₂ ha₂ h
    · intro e
      rcases (show a₁ ∈ A₂ ∪ (C₁ ∪ C₂) from e ▸ Set.mem_univ a₁) with h | h
      · exact n12 a₁ ha₁ h
      · exact n1C a₁ ha₁ h
    · intro x y hx hy
      have hx' : x ∈ A₂ := by
        rcases hcov x with h | h | h | h
        exacts [(hx (Or.inl h)).elim, h, (hx (Or.inr (Or.inl h))).elim,
          (hx (Or.inr (Or.inr h))).elim]
      have hy' : y ∈ A₁ := by
        rcases hcov y with h | h | h | h
        exacts [h, (hy (Or.inl h)).elim, (hy (Or.inr (Or.inl h))).elim,
          (hy (Or.inr (Or.inr h))).elim]
      refine ⟨fun e => n12 y hy' (by rw [← e]; exact hx'), fun he => hA y hy' x hx' he.symm⟩
    · intro x hxA hxB hne
      rcases hxA with h | h
      · rcases hxB with h' | h'
        · exact (n12 x h h').elim
        · exact (n1C x h h').elim
      · exact hadj x h hne
  by_cases h1 : ∃ a b, a ∈ C₁ ∧ b ∈ C₁ ∧ a ≠ b
  · by_cases h2 : ∃ a b, a ∈ C₂ ∧ b ∈ C₂ ∧ a ≠ b
    · refine Or.inr (Or.inr ⟨C₁, C₂, A₁, A₂, h1, h2, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, fun x => ?_, dC,
        ?_, ?_, d12, ?_, ?_, hanti, ?_⟩)
      · have := hcov x
        tauto
      · refine Set.disjoint_left.mpr fun x hx hx' => ?_
        rcases hx' with h | h
        · exact n1C x h (Or.inl hx)
        · exact n2C x h (Or.inl hx)
      · refine Set.disjoint_left.mpr fun x hx hx' => ?_
        rcases hx' with h | h
        · exact n1C x h (Or.inr hx)
        · exact n2C x h (Or.inr hx)
      · intro x hx y hy he
        rw [compl_adj] at he
        exact he.2 (hC x hx y hy)
      · intro x hx y hy
        rw [compl_adj]
        exact ⟨fun e => n12 x hx (by rw [e]; exact hy), hA x hx y hy⟩
      · rw [compl_compl]
        exact hpath
    · refine Or.inl (star c₂ (Or.inr hc₂) fun x hx hne => ?_)
      rcases hx with hx | hx
      · exact hC x hx c₂ hc₂
      · exact (hne (by_contra fun hn => h2 ⟨x, c₂, hx, hc₂, hn⟩)).elim
  · refine Or.inl (star c₁ (Or.inl hc₁) fun x hx hne => ?_)
    rcases hx with hx | hx
    · exact (hne (by_contra fun hn => h1 ⟨x, c₁, hx, hc₁, hn⟩)).elim
    · exact (hC c₁ hc₁ x hx).symm

end SimpleGraph.Berge
