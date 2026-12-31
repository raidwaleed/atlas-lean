/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Cycle
public import MathlibExt.Combinatorics.SimpleGraph.Berge.TightColoring
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-! # Basic graphs, star cutsets and two-joins

A finite graph is tight if its chromatic number equals its clique number. This file shows that
several structures make a graph tight, so that a smallest imperfect Berge graph has none of them.
Bipartite graphs, line graphs of bipartite graphs (`BiLine`) and double split graphs are tight. The
double split graphs are the bicographs of the first reference.

A graph has a star cutset if some set of vertices, one of which is adjacent to all others in the
set, separates the graph. If all proper induced subgraphs of a finite graph with a star cutset are
perfect, the graph is tight. The same holds for a finite Berge graph with a two-join: its vertices
split into two sides, each with two disjoint attachment sets, and the edges between the sides are
exactly those between corresponding attachment sets. In a `HasWeakTwoJoin` each side has at least
three vertices, and it is not a path with two edges between two single attachment vertices. The
first reference also asks that every component of a side meets both of its attachment sets.

Chudnovsky and Seymour use the star cutset lemma of Chvátal (1985) in the proof of 1.1. Chudnovsky,
Robertson, Seymour and Thomas credit Cornuéjols and Cunningham (1985) for two-joins.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (§1,
  basic graphs, two-joins and the proof of 1.1)][chudnovsky2006strong]
* M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, §1, proof of 1.1 and reference 4
  (2009; numbering of the revision of 27 April 2007)
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
  (IsPerfect lovasz_weak_perfect_graph_general)

private theorem tight_of_fibres {V W : Type*} [Finite V] (G : SimpleGraph V) (p : V → W)
    (hp : ∀ x y, G.Adj x y ↔ p x ≠ p y) : Tight G := by
  classical
  let R := Set.range p
  let _ : Fintype R := (Set.finite_range p).fintype
  let f : V → R := Set.rangeFactorization p
  have hf : Function.Surjective f := Set.rangeFactorization_surjective
  let e : R ↪ V := ⟨Function.surjInv hf, Function.injective_surjInv hf⟩
  have he (r : R) : f (e r) = r := Function.surjInv_eq hf r
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hy
    apply (hp _ _).mpr
    intro h
    have h' : f (e a) = f (e b) := Subtype.ext h
    rw [he, he] at h'
    exact hne (congrArg e h')
  · rw [Finset.card_map, Finset.card_univ]
    refine ⟨Coloring.mk (fun x => Fintype.equivFin R (f x)) ?_⟩
    intro x y h heq
    exact (hp x y).mp h (congrArg Subtype.val ((Fintype.equivFin R).injective heq))

section Cutsets

variable {V : Type*} {G : SimpleGraph V}

/-- A star cutset is the intersection of two proper sets covering the graph, with no edge between
their differences and a vertex of the intersection adjacent to all its other vertices. -/
def StarSplit (G : SimpleGraph V) : Prop :=
  ∃ (A B : Set V) (v : V), A ≠ Set.univ ∧ B ≠ Set.univ ∧ v ∈ A ∧ v ∈ B ∧
    (∀ x y, x ∉ A → y ∉ B → x ≠ y ∧ ¬G.Adj x y) ∧
    ∀ x, x ∈ A → x ∈ B → x ≠ v → G.Adj x v

variable [Fintype V]

private theorem ProperPerfect.colour_class (hp : ProperPerfect G) {A : Set V}
    (ha : A ≠ Set.univ) {v : V} (hv : v ∈ A) :
    ∃ S : Set V, v ∈ S ∧ S ⊆ A ∧ G.IsIndepSet S ∧
      ∀ Q : Finset V, G.IsNClique G.cliqueNum Q → (Q : Set V) ⊆ A → ∃ x ∈ Q, x ∈ S := by
  classical
  have ht := tight_of_perfect (hp A ha)
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp (Tight.iff_eq.mp ht).le
  let z := C ⟨v, hv⟩
  let S : Set V := {x | ∃ hx : x ∈ A, C ⟨x, hx⟩ = z}
  refine ⟨S, ⟨hv, rfl⟩, fun _ hx => hx.choose, ?_, ?_⟩
  · rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ _ hxy
    exact C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy (ex.trans ey.symm)
  · intro Q hQ hs
    let T := Q.subtype (· ∈ A)
    have e : T.map (Function.Embedding.subtype _) = Q := by
      rw [Finset.subtype_map]
      exact Finset.filter_true_of_mem fun x hx => hs hx
    have hT : (G.induce A).IsNClique G.cliqueNum T := by
      rwa [isNClique_induce_iff, e]
    have hl : Fintype.card (Fin (G.induce A).cliqueNum) ≤ T.card := by
      rw [Fintype.card_fin, hT.card_eq]
      exact G.cliqueNum_induce_le A
    obtain ⟨x, hx, ex⟩ := C.surjOn_of_card_le_isClique hT.isClique hl (Set.mem_univ z)
    exact ⟨x, Finset.mem_subtype.mp hx, x.property, ex⟩

private theorem ProperPerfect.tight_of_transversal (hp : ProperPerfect G) {S : Set V}
    (hne : S.Nonempty) (hi : G.IsIndepSet S)
    (ht : ∀ Q : Finset V, G.IsNClique G.cliqueNum Q → ∃ x ∈ Q, x ∈ S) : Tight G := by
  classical
  let T := Sᶜ
  have hT : T ≠ Set.univ := fun e => by
    obtain ⟨x, hx⟩ := hne
    exact (show x ∈ T from e.symm ▸ Set.mem_univ x) hx
  have hlt : (G.induce T).cliqueNum < G.cliqueNum := by
    apply lt_of_le_of_ne (G.cliqueNum_induce_le T)
    intro he
    obtain ⟨K, hK⟩ := (G.induce T).exists_isNClique_cliqueNum
    rw [he, isNClique_induce_iff] at hK
    obtain ⟨x, hx, hxS⟩ := ht _ hK
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.property hxS
  have htight (U : Set V) (hu : U ≠ Set.univ) : Tight (G.induce U) :=
    tight_of_perfect (hp U hu)
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp (Tight.iff_eq.mp (htight T hT)).le
  let f (x : V) : Option (Fin (G.induce T).cliqueNum) :=
    if h : x ∈ T then some (C ⟨x, h⟩) else none
  have hc : G.Coloring (Option (Fin (G.induce T).cliqueNum)) := by
    refine Coloring.mk f ?_
    intro x y hxy
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simpa [f, hx, hy] using (C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy)
    · simp [f, hx, hy]
    · simp [f, hx, hy]
    · exact (hi (not_not.mp hx) (not_not.mp hy) hxy.ne hxy).elim
  apply Tight.iff_eq.mpr
  exact le_antisymm (Colorable.chromaticNumber_le (hc.colorable.mono (by simpa using hlt)))
    cliqueNum_le_chromaticNumber

/-- **Star cutsets.** A finite graph with a star cutset is tight if all its proper induced subgraphs
are perfect. This is the form of the obstruction of Chvátal (1985) used in §1 of the reference.

Source: M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, §1 (2009; numbering of the
revision of 27 April 2007). -/
theorem StarSplit.tight (h : StarSplit G) (hp : ProperPerfect G) : Tight G := by
  obtain ⟨A, B, v, ha, hb, hva, hvb, hsep, hv⟩ := h
  obtain ⟨S, hvs, hsa, hs, hS⟩ := hp.colour_class ha hva
  obtain ⟨T, hvt, htb, ht, hT⟩ := hp.colour_class hb hvb
  have hn : ∀ x ∈ S, ∀ y ∈ T, x ≠ y → ¬G.Adj x y := by
    intro x hx y hy hxy hadj
    have hxb : x ∉ B := by
      intro hxb
      by_cases e : x = v
      · subst x
        exact ht hvt hy hxy hadj
      exact hs hx hvs e (hv x (hsa hx) hxb e)
    have hya : y ∉ A := by
      intro hya
      by_cases e : y = v
      · subst y
        exact hs hx hvs hxy hadj
      exact ht hy hvt e (hv y hya (htb hy) e)
    exact (hsep y x hya hxb).2 hadj.symm
  refine hp.tight_of_transversal (S := S ∪ T) ⟨v, Or.inl hvs⟩ ?_ ?_
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact hs hx hy hxy
    · exact hn x hx y hy hxy
    · exact fun he => hn y hy x hx hxy.symm he.symm
    · exact ht hx hy hxy
  · intro Q hQ
    by_cases hqa : (Q : Set V) ⊆ A
    · obtain ⟨x, hx, hxs⟩ := hS Q hQ hqa
      exact ⟨x, hx, Or.inl hxs⟩
    obtain ⟨x, hx, hxa⟩ := Set.not_subset.mp hqa
    have hqb : (Q : Set V) ⊆ B := by
      intro y hy
      by_contra hyb
      obtain ⟨hne, hna⟩ := hsep x y hxa hyb
      exact hna (hQ.isClique hx hy hne)
    obtain ⟨y, hy, hyt⟩ := hT Q hQ hqb
    exact ⟨y, hy, Or.inr hyt⟩

end Cutsets

section TriangleFree

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite bipartite graph is tight. -/
theorem tight_of_bipartite [Finite V] (hb : G.IsBipartite) : Tight G := by
  classical
  by_cases he : G = ⊥
  · subst G
    exact tight_of_fibres _ (fun _ => ()) fun _ _ => by simp
  obtain ⟨x, y, ha⟩ := ne_bot_iff_exists_adj.mp he
  refine ⟨{x,y}, ?_, ?_⟩
  · simp [ha, ha.ne]
  · simpa [ha.ne] using (show G.Colorable 2 from hb)

end TriangleFree

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- **Line graphs of bipartite graphs.** Every vertex `x` of `G` stands for an edge of a bipartite
graph, between `l x` on the left and `r x` on the right. Two vertices are adjacent exactly when they
are different and agree in one of these two labels, and no two different vertices agree in both. The
labels are taken from the vertices of `G` itself. -/
def BiLine (G : SimpleGraph V) : Prop :=
  ∃ l r : V → V, (∀ x y, G.Adj x y ↔ x ≠ y ∧ (l x = l y ∨ r x = r y)) ∧
    ∀ x y, l x = l y → r x = r y → x = y

/-- Labels from any type may be replaced by vertices: each label by some vertex that has it. -/
private theorem exists_labels {A : Type*} (f : V → A) :
    ∃ g : V → V, ∀ x y, g x = g y ↔ f x = f y := by
  have some (a : Set.range f) : ∃ x, f x = a := a.2
  choose g hg using some
  refine ⟨fun x => g ⟨f x, x, rfl⟩, fun x y => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have := congrArg f e
    rwa [hg, hg] at this
  · simp only [e]

/- To show that a graph is the line graph of some bipartite graph, the labels in `BiLine` may be
taken from any two types. -/
theorem BiLine.of_labels {A B : Type*} (l : V → A) (r : V → B)
    (h : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (l x = l y ∨ r x = r y))
    (inj : ∀ x y, l x = l y → r x = r y → x = y) : BiLine G := by
  obtain ⟨l', hl⟩ := exists_labels l
  obtain ⟨r', hr⟩ := exists_labels r
  exact ⟨l', r', fun x y => by rw [h, hl, hr], fun x y a b =>
    inj x y ((hl x y).mp a) ((hr x y).mp b)⟩

private theorem tight_of_endpoints {A : Type*} [Finite A] [Finite V] (l r : V → A)
    (h : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (l x = l y ∨ r x = r y)) : Tight G := by
  classical
  let _ := Fintype.ofFinite V
  have bound (f : V → A) (hf : ∀ x y, f x = f y → l x = l y ∨ r x = r y) (a : A) :
      (Finset.univ.filter (fun x => f x = a)).card ≤ G.cliqueNum := by
    apply IsClique.card_le_cliqueNum
    intro x hx y hy hxy
    exact (h x y).mpr ⟨hxy, hf x y ((Finset.mem_filter.mp hx).2.trans
      (Finset.mem_filter.mp hy).2.symm)⟩
  obtain ⟨C, hl, hr⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.multigraph_bounded_color
      G.cliqueNum A A V l r (bound l fun _ _ => Or.inl) (bound r fun _ _ => Or.inr)
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  refine ⟨Q, hQ.isClique, ?_⟩
  rw [hQ.card_eq]
  refine ⟨Coloring.mk C ?_⟩
  intro x y hxy he
  rcases (h x y).mp hxy with ⟨hne, e | e⟩
  · exact hne (hl x y e he)
  · exact hne (hr x y e he)

/-- Finite line graphs of bipartite graphs are perfect. -/
theorem BiLine.perfect [Fintype V] (h : BiLine G) : IsPerfect G := by
  classical
  obtain ⟨l, r, h, _⟩ := h
  intro S
  apply Tight.iff_eq.mp
  apply tight_of_endpoints (fun x : S => l x.val) (fun x : S => r x.val)
  intro x y
  change G.Adj x.val y.val ↔ _
  simpa only [Subtype.val_inj, ne_eq] using h x.val y.val

/-- **Double split graph.** There are at least two rows and two columns. Each row is an edge and
each column a nonedge. Distinct rows have no edges between them, distinct columns are completely
joined, and every row meets every column by a matching of size two. These are the bicographs in §1
of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(§1)][chudnovsky2006strong]. -/
def DoubleSplit (G : SimpleGraph V) : Prop :=
  ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ ∃ (e : ((Fin m × Bool) ⊕ (Fin n × Bool)) ≃ V)
      (σ : Fin m → Fin n → Bool ≃ Bool),
    (∀ i k a b, G.Adj (e (.inl (i, a))) (e (.inl (k, b))) ↔ i = k ∧ a ≠ b) ∧
    (∀ j k a b, G.Adj (e (.inr (j, a))) (e (.inr (k, b))) ↔ j ≠ k) ∧
    ∀ i j a b, G.Adj (e (.inl (i, a))) (e (.inr (j, b))) ↔ σ i j a = b

private theorem tight_of_palette {K : Type*} [Finite K] (C : G.Coloring K) (q : K → V)
    (hq : ∀ i j, i ≠ j → G.Adj (q i) (q j)) : Tight G := by
  let _ := Fintype.ofFinite K
  have hi : Function.Injective q := fun i j h => by_contra fun he => (hq i j he).ne h
  refine ⟨Finset.univ.map ⟨q, hi⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    exact hq i j (fun he => hxy (congrArg q he))
  · simpa using C.colorable

/-- A double split graph is tight. -/
theorem DoubleSplit.tight (h : DoubleSplit G) : Tight G := by
  obtain ⟨m, n, hm, hn, e, σ, hA, hB, hAB⟩ := h
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let paint (j : Fin n) (b : Bool) : Option (Fin n) :=
    if j = j₀ ∧ b = true then none else some j
  have hp (j k : Fin n) (a b : Bool) (he : paint j a = paint k b) : j = k := by
    unfold paint at he
    split_ifs at he <;> grind
  have hinj : Function.Injective (paint j₀) := by
    intro a b
    cases a <;> cases b <;> simp [paint]
  let c : (Fin m × Bool) ⊕ (Fin n × Bool) → Option (Fin n)
    | .inl (i, a) => paint j₀ (!(σ i j₀ a))
    | .inr (j, b) => paint j b
  have cross (i j a b) (ha : G.Adj (e (.inl (i, a))) (e (.inr (j, b)))) :
      c (.inl (i, a)) ≠ c (.inr (j, b)) := by
    intro he
    have h₀ := hp j₀ j (!(σ i j₀ a)) b he
    subst j
    have hne : (!(σ i j₀ a)) = σ i j₀ a := (hinj he).trans ((hAB i j₀ a b).mp ha).symm
    cases hs : σ i j₀ a <;> simp [hs] at hne
  have hc : ∀ x y, G.Adj (e x) (e y) → c x ≠ c y := by
    rintro (⟨i, a⟩ | ⟨j, b⟩) (⟨k, s⟩ | ⟨l, t⟩) hadj
    · obtain ⟨rfl, hne⟩ := (hA _ _ _ _).mp hadj
      intro he
      have hh : (!(σ i j₀ a)) = (!(σ i j₀ s)) := hinj he
      exact hne ((σ i j₀).injective (by simpa using hh))
    · exact cross _ _ _ _ hadj
    · exact (cross _ _ _ _ hadj.symm).symm
    · exact fun he => (hB _ _ _ _).mp hadj (hp j l b t he)
  let C : G.Coloring (Option (Fin n)) := Coloring.mk (c ∘ e.symm) (by
    intro x y hxy
    exact hc (e.symm x) (e.symm y) (by simpa using hxy))
  let q : Option (Fin n) → V
    | none => e (.inl (i₀, true))
    | some j => e (.inr (j, σ i₀ j true))
  apply tight_of_palette C q
  rintro (_ | j) (_ | k) hne
  · exact (hne rfl).elim
  · exact (hAB _ _ _ _).mpr rfl
  · exact ((hAB _ _ _ _).mpr rfl).symm
  · exact (hB _ _ _ _).mpr (fun he => hne (congrArg some he))

end Basic

section HasWeakTwoJoin

variable {V : Type*} {G : SimpleGraph V}

/-- One side of a two-join, with at least three vertices and two disjoint nonempty ports, its
attachment sets. -/
structure Wing (V : Type*) where
  /-- The vertices of the side. -/
  zone : Set V
  /-- The two attachment sets. -/
  port : Bool → Set V
  /-- The attachment sets lie in the side. -/
  sub : ∀ i, port i ⊆ zone
  /-- Both attachment sets are nonempty. -/
  live : ∀ i, (port i).Nonempty
  /-- The attachment sets are disjoint. -/
  unique : ∀ {x i j}, x ∈ port i → x ∈ port j → i = j
  /-- The side has at least three vertices. -/
  large : ∀ a b : V, ∃ z ∈ zone, z ≠ a ∧ z ≠ b

/-- Two wings partition the vertices. Cross edges join exactly the pairs of matching ports. -/
structure Seam (G : SimpleGraph V) (X Y : Wing V) : Prop where
  /-- Every vertex lies on exactly one side. -/
  partition : ∀ x, x ∈ X.zone ↔ x ∉ Y.zone
  /-- Two vertices on different sides are adjacent exactly when they lie in matching ports. -/
  cross : ∀ {x y}, x ∈ X.zone → y ∈ Y.zone →
    (G.Adj x y ↔ ∃ i, x ∈ X.port i ∧ y ∈ Y.port i)

/-- A side of a two-join is a short path if it consists of three vertices `a`, `m`, `b`, where `a`
and `b` are the only attachment vertices, both adjacent to `m` and not to each other. -/
def Wing.Short (G : SimpleGraph V) (X : Wing V) : Prop :=
  ∃ a m b, X.zone = {a, m, b} ∧ X.port true = {a} ∧ X.port false = {b} ∧
    G.Adj a m ∧ G.Adj m b ∧ ¬G.Adj a b

/- A side with two vertices in one attachment set is not a short path. -/
theorem Wing.not_short_of_port {X : Wing V} {i : Bool} {x y : V} (hx : x ∈ X.port i)
    (hy : y ∈ X.port i) (xy : x ≠ y) : ¬X.Short G := by
  rintro ⟨a, m, b, -, pa, pb, -⟩
  cases i
  · rw [pb] at hx hy
    exact xy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
  · rw [pa] at hx hy
    exact xy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)

/- A side with an edge between its attachment sets is not a short path. -/
theorem Wing.not_short_of_adj {X : Wing V} {x y : V} (hx : x ∈ X.port true)
    (hy : y ∈ X.port false) (e : G.Adj x y) : ¬X.Short G := by
  rintro ⟨a, m, b, -, pa, pb, -, -, ab⟩
  rw [pa] at hx
  rw [pb] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at e
  exact ab e

/- A side with four vertices is not a short path. -/
theorem Wing.not_short_of_four {X : Wing V} {x y z t : V} (hx : x ∈ X.zone) (hy : y ∈ X.zone)
    (hz : z ∈ X.zone) (ht : t ∈ X.zone) (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t) (yz : y ≠ z)
    (yt : y ≠ t) (zt : z ≠ t) : ¬X.Short G := by
  rintro ⟨a, m, b, zone, -⟩
  have three : ∀ v ∈ X.zone, v = a ∨ v = m ∨ v = b := by
    intro v hv
    rw [zone, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    exact hv
  rcases three x hx with h₁ | h₁ | h₁ <;> rcases three y hy with h₂ | h₂ | h₂ <;>
    rcases three z hz with h₃ | h₃ | h₃ <;> rcases three t ht with h₄ | h₄ | h₄ <;>
    first
      | exact xy (h₁.trans h₂.symm)
      | exact xz (h₁.trans h₃.symm)
      | exact xt (h₁.trans h₄.symm)
      | exact yz (h₂.trans h₃.symm)
      | exact yt (h₂.trans h₄.symm)
      | exact zt (h₃.trans h₄.symm)

/-- **Two-join, without the condition on components.** Each side has at least three vertices, and no
side is a path with two edges between two single attachment vertices. The two-joins in §1 of the
reference also ask that every component of a side meets both of its attachment sets.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(§1)][chudnovsky2006strong]. -/
def HasWeakTwoJoin (G : SimpleGraph V) : Prop := ∃ X Y, Seam G X Y ∧ ¬X.Short G ∧ ¬Y.Short G

variable {X Y : Wing V}

private theorem Seam.flip (h : Seam G X Y) : Seam G Y X where
  partition x := by rw [h.partition]; simp
  cross hx hy := by rw [adj_comm, h.cross hy hx]; simp only [and_comm]

private theorem Seam.clean_pair (h : Seam G X Y) (i : Bool) {x y : V}
    (hx : x ∈ X.zone) (hy : y ∈ Y.port i) (he : G.Adj x y) : x ∈ X.port i := by
  obtain ⟨j, hxj, hyj⟩ := (h.cross hx (Y.sub i hy)).mp he
  exact Y.unique hyj hy ▸ hxj

/-- Independent copies of a proper induced subgraph preserve perfection. -/
private theorem ProperPerfect.pullback_of_missing [Fintype V] (hp : ProperPerfect G)
    (f : V → V) (hf : ¬Function.Surjective f) : IsPerfect (G.comap f) := by
  classical
  intro S
  apply Tight.iff_eq.mp
  let g (x : S) := f x
  have hm : Set.range g ≠ Set.univ := by
    intro e
    apply hf
    intro y
    obtain ⟨x, hx⟩ := (show y ∈ Set.range g by rw [e]; trivial)
    exact ⟨x, hx⟩
  have ht (A : Set V) (h : A ≠ Set.univ) : Tight (G.induce A) := tight_of_perfect (hp A h)
  obtain ⟨Q, hQ, ⟨C⟩⟩ := ht _ hm
  let d := Set.rangeFactorization g
  have hd : Function.Surjective d := Set.rangeFactorization_surjective
  let r := Function.surjInv hd
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
  refine tight_of_palette (Coloring.mk (fun x : S => C (d x)) ?_) (fun i => r (e i).val) ?_
  · intro x y h
    exact C.valid (v := d x) (w := d y) h
  · intro i j hij
    have hn : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
    change (G.induce (Set.range g)).Adj (d (r (e i).val)) (d (r (e j).val))
    rw [show ∀ y, d (r y) = y from Function.surjInv_eq hd,
      show ∀ y, d (r y) = y from Function.surjInv_eq hd]
    exact hQ (e i).property (e j).property hn

/-- Choose one vertex per port so that the two representatives are adjacent only if the ports are
completely joined. -/
private theorem Wing.markers (Y : Wing V) (G : SimpleGraph V) :
    ∃ a : Bool → V, (∀ i, a i ∈ Y.port i) ∧
      ∀ {i j}, i ≠ j → G.Adj (a i) (a j) → ∀ x ∈ Y.port i, ∀ y ∈ Y.port j, G.Adj x y := by
  have ex : ∃ x ∈ Y.port false, ∃ y ∈ Y.port true,
      G.Adj x y → ∀ u ∈ Y.port false, ∀ v ∈ Y.port true, G.Adj u v := by
    by_cases h : ∀ u ∈ Y.port false, ∀ v ∈ Y.port true, G.Adj u v
    · exact ⟨_, (Y.live false).choose_spec, _, (Y.live true).choose_spec, fun _ => h⟩
    push Not at h
    obtain ⟨u, hu, v, hv, hn⟩ := h
    exact ⟨u, hu, v, hv, fun h => (hn h).elim⟩
  obtain ⟨x, hx, y, hy, he⟩ := ex
  refine ⟨fun b => if b then y else x, ?_, ?_⟩
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) (_ | _) hn h u hu v hv
    · exact (hn rfl).elim
    · exact he h u hu v hv
    · exact (he h.symm v hv u hu).symm
    · exact (hn rfl).elim

/- Every nonempty vertex set in a finite graph contains a nonempty clique of maximum size in that
set. -/
theorem Internal.max_port_clique [Finite V] (G : SimpleGraph V) (A : Set V) (ha : A.Nonempty) :
    ∃ K : Finset V, (K : Set V) ⊆ A ∧ G.IsClique K ∧ K.Nonempty ∧
      ∀ L : Finset V, (L : Set V) ⊆ A → G.IsClique L → L.card ≤ K.card := by
  classical
  let _ := Fintype.ofFinite V
  let D := Finset.univ.filter (fun K : Finset V => (K : Set V) ⊆ A ∧ G.IsClique K)
  obtain ⟨x, hx⟩ := ha
  have hx' : ({x} : Finset V) ∈ D := by simp [D, hx]
  obtain ⟨K, hK, hk⟩ := Finset.exists_max_image D Finset.card ⟨_, hx'⟩
  obtain ⟨hsub, hcl⟩ := (Finset.mem_filter.mp hK).2
  exact ⟨K, hsub, hcl, Finset.card_pos.mp (by simpa using hk _ hx'),
    fun L hs hc => hk L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hc⟩)⟩

/-- A colour assignment on one side and on a maximum clique in each opposite port. -/
private structure SidePaint (G : SimpleGraph V) (X Y : Wing V) where
  c : V → Fin G.cliqueNum
  K : Bool → Finset V
  sub : ∀ i, (K i : Set V) ⊆ Y.port i
  large : ∀ i, (K i).Nonempty
  maximal : ∀ i (L : Finset V), (L : Set V) ⊆ Y.port i → G.IsClique L → L.card ≤ (K i).card
  valid : ∀ {x y}, x ∈ X.zone → y ∈ X.zone → G.Adj x y → c x ≠ c y
  inj : ∀ i, Set.InjOn c (K i)
  avoid : ∀ i, ∀ x ∈ X.port i, ∀ y ∈ K i, c x ≠ c y

private theorem Seam.paint [Fintype V] (h : Seam G X Y) (hp : ProperPerfect G) :
    Nonempty (SidePaint G X Y) := by
  classical
  choose K hK hcl hne hmax using fun i => max_port_clique G (Y.port i) (Y.live i)
  obtain ⟨a, ha, hall⟩ := Y.markers G
  let f (x : V) := if x ∈ X.zone then x else if x ∈ Y.port true then a true else a false
  have fx {x : V} (hx : x ∈ X.zone) : f x = x := by simp [f, hx]
  have fy {i : Bool} {x : V} (hx : x ∈ Y.port i) : f x = a i := by
    have hn : x ∉ X.zone := fun e => (h.partition x).mp e (Y.sub i hx)
    cases i with
    | true => simp [f, hn, hx]
    | false =>
      have hh : x ∉ Y.port true := fun e => Bool.false_ne_true (Y.unique hx e)
      simp [f, hn, hh]
  have nf : ¬Function.Surjective f := by
    obtain ⟨z, hz, h₀, h₁⟩ := Y.large (a false) (a true)
    intro hs
    obtain ⟨x, rfl⟩ := hs z
    by_cases hx : x ∈ X.zone
    · exact (h.partition x).mp hx ((fx hx) ▸ hz)
    · unfold f at h₀ h₁
      split_ifs at h₀ h₁ <;> contradiction
  let H := (Gᶜ.comap f)ᶜ
  have pH : IsPerfect H :=
    (lovasz_weak_perfect_graph_general _).mp (hp.compl.pullback_of_missing f nf)
  have adj (x y : V) : H.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ G.Adj (f x) (f y)) := by
    simp only [H, compl_adj, comap_adj]
    tauto
  let U : Set V := X.zone ∪ {x | ∃ i, x ∈ K i}
  have hk {i : Bool} {x : V} (hx : x ∈ K i) : x ∈ U := Or.inr ⟨i, hx⟩
  have cross {i : Bool} {x y : V} (hx : x ∈ X.zone) (hy : y ∈ K i) :
      H.Adj x y ↔ x ∈ X.port i := by
    have hna := (h.partition x).mp hx
    have hxy : x ≠ y := fun e => hna (e.symm ▸ Y.sub i (hK i hy))
    have hxa : x ≠ a i := fun e => hna (e.symm ▸ Y.sub i (ha i))
    rw [adj, fx hx, fy (hK i hy), and_iff_right hxy, or_iff_right hxa]
    exact ⟨h.clean_pair i hx (ha i), fun hh =>
      (h.cross hx (Y.sub i (ha i))).mpr ⟨i, hh, ha i⟩⟩
  have mono {x y : V} (hx : x ∈ U) (hy : y ∈ U) (ha' : H.Adj x y) : G.Adj x y := by
    rcases hx with hx | ⟨i, hx⟩ <;> rcases hy with hy | ⟨j, hy⟩
    · simpa [adj x y, fx hx, fx hy, ha'.ne] using ha'
    · exact (h.cross hx (Y.sub j (hK j hy))).mpr ⟨j, (cross hx hy).mp ha', hK j hy⟩
    · exact ((h.cross hy (Y.sub i (hK i hx))).mpr ⟨i, (cross hy hx).mp ha'.symm, hK i hx⟩).symm
    · by_cases he : i = j
      · subst j
        exact hcl i hx hy ha'.ne
      rw [adj, fy (hK i hx), fy (hK j hy)] at ha'
      rcases ha'.2 with e | e
      · exact (he (Y.unique (e ▸ ha i) (ha j))).elim
      exact hall he e x (hK i hx) y (hK j hy)
  have hw : (H.induce U).cliqueNum ≤ G.cliqueNum := by
    obtain ⟨Q, hQ⟩ := (H.induce U).exists_isNClique_cliqueNum
    rw [← hQ.card_eq]
    have hcg : (G.induce U).IsClique Q := fun {x} hx {y} hy hxy =>
      mono x.property y.property (hQ.isClique hx hy hxy)
    exact hcg.card_le_cliqueNum.trans (G.cliqueNum_induce_le U)
  obtain ⟨C⟩ := (chromaticNumber_le_iff_colorable.mp (pH U).le).mono hw
  obtain ⟨x₀, hx₀⟩ := X.live false
  let c (x : V) := if hx : x ∈ U then C ⟨x, hx⟩ else C ⟨x₀, Or.inl (X.sub _ hx₀)⟩
  have valid {x y : V} (hx : x ∈ U) (hy : y ∈ U) (he : H.Adj x y) : c x ≠ c y := by
    simpa [c, hx, hy] using C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) he
  refine ⟨⟨c, K, hK, hne, hmax, ?_, ?_, ?_⟩⟩
  · intro x y hx hy he
    exact valid (Or.inl hx) (Or.inl hy) ((adj x y).mpr ⟨he.ne, Or.inr (by rwa [fx hx, fx hy])⟩)
  · intro i x hx y hy he
    by_contra hn
    exact valid (hk hx) (hk hy) ((adj x y).mpr
      ⟨hn, Or.inl ((fy (hK i hx)).trans (fy (hK i hy)).symm)⟩) he
  · intro i x hx y hy
    exact valid (Or.inl (X.sub i hx)) (hk hy) ((cross (X.sub i hx) hy).mpr hx)

private theorem SidePaint.hits (p : SidePaint G X Y) {Q : Finset V}
    (hQ : G.IsNClique G.cliqueNum Q) (hs : (Q : Set V) ⊆ X.zone) (z : Fin G.cliqueNum) :
    ∃ x ∈ Q, p.c x = z := by
  classical
  have hi : Set.InjOn p.c Q := by
    intro x hx y hy he
    exact by_contra fun hn => p.valid (hs hx) (hs hy) (hQ.isClique hx hy hn) he
  have he : Q.image p.c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_iff.mpr hi, hQ.card_eq, Finset.card_univ, Fintype.card_fin]
  exact Finset.mem_image.mp (he.symm ▸ Finset.mem_univ z)

private theorem SidePaint.port_hit (p : SidePaint G X Y) (h : Seam G X Y) {Q : Finset V}
    (hQ : G.IsNClique G.cliqueNum Q) {i : Bool} {x y : V}
    (hx : x ∈ Q) (hx' : x ∈ X.port i) (hy : y ∈ Q) (hy' : y ∈ Y.port i)
    {z : V} (hz : z ∈ X.port i) : ∃ u ∈ Q, u ∈ X.zone ∧ p.c u = p.c z := by
  classical
  let R := Q.filter (· ∈ X.zone)
  let L := Q.filter (· ∉ X.zone)
  have hr : (R : Set V) ⊆ X.port i := by
    intro v hv
    obtain ⟨hvq, hvx⟩ := Finset.mem_filter.mp hv
    have hne : v ≠ y := fun he => (h.partition v).mp hvx (he.symm ▸ Y.sub i hy')
    exact h.clean_pair i hvx hy' (hQ.isClique hvq hy hne)
  have hl : (L : Set V) ⊆ Y.port i := by
    intro v hv
    obtain ⟨hvq, hvx⟩ := Finset.mem_filter.mp hv
    have hvy : v ∈ Y.zone := not_not.mp fun hn => hvx ((h.partition v).mpr hn)
    have hne : v ≠ x := fun he => hvx (he.symm ▸ X.sub i hx')
    exact h.flip.clean_pair i hvy hx' (hQ.isClique hvq hx hne)
  have hL : L.card ≤ (p.K i).card := p.maximal i L hl
    (hQ.isClique.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hi : Set.InjOn p.c R := by
    intro a ha b hb he
    apply by_contra
    intro hn
    exact p.valid (X.sub i (hr ha)) (X.sub i (hr hb)) (hQ.isClique
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hn) he
  have hd : Disjoint (R.image p.c) ((p.K i).image p.c) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hb
    exact p.avoid i v (hr hv) u hu he.symm
  have hu : R.image p.c ∪ (p.K i).image p.c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_iff.mpr hi,
      Finset.card_image_iff.mpr (p.inj i), Finset.card_univ, Fintype.card_fin, ← hQ.card_eq]
    have he : R.card + L.card = Q.card := Finset.card_filter_add_card_filter_not (· ∈ X.zone)
    omega
  have hm : p.c z ∈ R.image p.c ∪ (p.K i).image p.c := hu.symm ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hm with hr' | hl'
  · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hr'
    obtain ⟨huq, hux⟩ := Finset.mem_filter.mp hu
    exact ⟨u, huq, hux, he⟩
  · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hl'
    exact (p.avoid i z hz u hu he.symm).elim

private theorem opposite_flags {K : Type*} (P : Bool → K → Prop)
    (yes : ∀ i, ∃ c, P i c) (no : ∀ i, ∃ c, ¬P i c) :
    ∃ a b, ∀ i, P i a ↔ ¬P i b := by
  classical
  obtain ⟨a, ha⟩ := yes false
  obtain ⟨b, hb⟩ := no false
  obtain ⟨c, hc⟩ := yes true
  obtain ⟨d, hd⟩ := no true
  by_cases h : P true a ↔ P true b
  · obtain ⟨z, hz⟩ : ∃ z, P true z ↔ ¬P true a := by
      by_cases he : P true a
      · exact ⟨d, by tauto⟩
      · exact ⟨c, by tauto⟩
    by_cases he : P false z
    · exact ⟨z, b, by rintro (_ | _) <;> tauto⟩
    · exact ⟨z, a, by rintro (_ | _) <;> tauto⟩
  exact ⟨a, b, by rintro (_ | _) <;> tauto⟩

/-- A triangle-free set on one side, independent in each port, meeting internal maximum cliques at
least twice and maximum cliques across a port at least once. -/
private structure Slice (G : SimpleGraph V) (X Y : Wing V) where
  U : Set V
  sub : U ⊆ X.zone
  triangle : ∀ {x y z}, x ∈ U → y ∈ U → z ∈ U → G.Adj x y → G.Adj y z → ¬G.Adj x z
  port : ∀ i, G.IsIndepSet (U ∩ X.port i)
  inside : ∀ Q : Finset V, G.IsNClique G.cliqueNum Q → (Q : Set V) ⊆ X.zone →
    ∃ x ∈ Q, x ∈ U ∧ ∃ y ∈ Q, y ∈ U ∧ x ≠ y
  bridge : ∀ Q : Finset V, G.IsNClique G.cliqueNum Q → ∀ i, ∀ x ∈ Q, x ∈ X.port i →
    ∀ y ∈ Q, y ∈ Y.port i → ∃ u ∈ Q, u ∈ U

private theorem SidePaint.slice (p : SidePaint G X Y) (h : Seam G X Y) :
    Nonempty (Slice G X Y) := by
  let P (i : Bool) (c : Fin G.cliqueNum) := ∃ x ∈ X.port i, p.c x = c
  have yes (i : Bool) : ∃ c, P i c := by
    obtain ⟨x, hx⟩ := X.live i
    exact ⟨_, x, hx, rfl⟩
  have no (i : Bool) : ∃ c, ¬P i c := by
    obtain ⟨y, hy⟩ := p.large i
    exact ⟨p.c y, fun ⟨x, hx, he⟩ => p.avoid i x hx y hy he⟩
  obtain ⟨a, b, hab⟩ := opposite_flags P yes no
  have hne : a ≠ b := by
    rintro rfl
    exact iff_not_self (hab false)
  let U : Set V := {x | x ∈ X.zone ∧ (p.c x = a ∨ p.c x = b)}
  refine ⟨⟨U, fun _ hx => hx.1, ?_, ?_, ?_, ?_⟩⟩
  · rintro x y z ⟨hx, ex⟩ ⟨hy, ey⟩ ⟨hz, ez⟩ hxy hyz hxz
    have e₁ := p.valid hx hy hxy
    have e₂ := p.valid hy hz hyz
    have e₃ := p.valid hx hz hxz
    grind
  · rintro i x ⟨⟨hx, ex⟩, hxi⟩ y ⟨⟨hy, ey⟩, hyi⟩ _ hxy
    have e := p.valid hx hy hxy
    rcases ex with ex | ex <;> rcases ey with ey | ey
    · exact e (ex.trans ey.symm)
    · exact (hab i).mp ⟨x, hxi, ex⟩ ⟨y, hyi, ey⟩
    · exact (hab i).mp ⟨y, hyi, ey⟩ ⟨x, hxi, ex⟩
    · exact e (ex.trans ey.symm)
  · intro Q hQ hs
    obtain ⟨x, hx, ex⟩ := p.hits hQ hs a
    obtain ⟨y, hy, ey⟩ := p.hits hQ hs b
    exact ⟨x, hx, ⟨hs hx, Or.inl ex⟩, y, hy, ⟨hs hy, Or.inr ey⟩,
      fun he => hne (ex.symm.trans ((congrArg p.c he).trans ey))⟩
  · intro Q hQ i x hx hxi y hy hyi
    obtain ⟨z, hz, he⟩ : ∃ z ∈ X.port i, p.c z = a ∨ p.c z = b := by
      by_cases hb : P i b
      · obtain ⟨z, hz, he⟩ := hb
        exact ⟨z, hz, Or.inr he⟩
      obtain ⟨z, hz, he⟩ := (hab i).mpr hb
      exact ⟨z, hz, Or.inl he⟩
    obtain ⟨u, hu, hus, eu⟩ := p.port_hit h hQ hx hxi hy hyi hz
    exact ⟨u, hu, hus, eu.symm ▸ he⟩

private theorem Slice.mixed (s : Slice G X Y) (t : Slice G Y X) (h : Seam G X Y)
    {x y z : V} (hx : x ∈ s.U) (hy : y ∈ s.U) (hz : z ∈ t.U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  obtain ⟨i, hxi, hzi⟩ := (h.cross (s.sub hx) (t.sub hz)).mp hxz
  exact s.port i ⟨hx, hxi⟩ ⟨hy, h.clean_pair i (s.sub hy) hzi hyz⟩ hxy.ne hxy

private theorem Slice.no_triangle (s : Slice G X Y) (t : Slice G Y X) (h : Seam G X Y)
    {x y z : V} (hx : x ∈ s.U ∪ t.U) (hy : y ∈ s.U ∪ t.U) (hz : z ∈ s.U ∪ t.U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact s.triangle hx hy hz hxy hyz hxz
  · exact s.mixed t h hx hy hz hxy hyz hxz
  · exact s.mixed t h hx hz hy hxz hyz.symm hxy
  · exact t.mixed s h.flip hy hz hx hyz hxz.symm hxy.symm
  · exact s.mixed t h hy hz hx hyz hxz.symm hxy.symm
  · exact t.mixed s h.flip hx hz hy hxz hyz.symm hxy
  · exact t.mixed s h.flip hx hy hz hxy hyz hxz
  · exact t.triangle hx hy hz hxy hyz hxz

private theorem Slice.twice (s : Slice G X Y) (t : Slice G Y X) (h : Seam G X Y)
    (Q : Finset V) (hQ : G.IsNClique G.cliqueNum Q) :
    ∃ x ∈ Q, x ∈ s.U ∪ t.U ∧ ∃ y ∈ Q, y ∈ s.U ∪ t.U ∧ x ≠ y := by
  by_cases hX : (Q : Set V) ⊆ X.zone
  · obtain ⟨x, hx, hxs, y, hy, hys, hne⟩ := s.inside Q hQ hX
    exact ⟨x, hx, Or.inl hxs, y, hy, Or.inl hys, hne⟩
  by_cases hY : (Q : Set V) ⊆ Y.zone
  · obtain ⟨x, hx, hxt, y, hy, hyt, hne⟩ := t.inside Q hQ hY
    exact ⟨x, hx, Or.inr hxt, y, hy, Or.inr hyt, hne⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hY
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hX
  have hxx := (h.partition x).mpr hx'
  have hyy := (h.flip.partition y).mpr hy'
  have e := hQ.isClique hx hy (fun he => hx' (he.symm ▸ hyy))
  obtain ⟨i, hi, hj⟩ := (h.cross hxx hyy).mp e
  obtain ⟨a, ha, has⟩ := s.bridge Q hQ i x hx hi y hy hj
  obtain ⟨b, hb, hbt⟩ := t.bridge Q hQ i y hy hj x hx hi
  exact ⟨a, ha, Or.inl has, b, hb, Or.inr hbt, fun he =>
    (h.partition a).mp (s.sub has) (he.symm ▸ t.sub hbt)⟩

variable [Fintype V]

private theorem _root_.SimpleGraph.IsBerge.tight_of_slice (hg : IsBerge G) (hp : ProperPerfect G)
    (U : Set V)
    (ht : ∀ {x y z}, x ∈ U → y ∈ U → z ∈ U → G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (hh : ∀ Q : Finset V, G.IsNClique G.cliqueNum Q →
      ∃ x ∈ Q, x ∈ U ∧ ∃ y ∈ Q, y ∈ U ∧ x ≠ y) : Tight G := by
  classical
  have hb : (G.induce U).IsBipartite := by
    rcases (hg.of_embedding (Embedding.induce U)).bipartite_or_triangle with h | h
    · exact h
    obtain ⟨Q, hQ⟩ := (G.induce U).exists_isNClique_cliqueNum
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      Finset.two_lt_card.mp (show 2 < Q.card by rw [hQ.card_eq]; exact h)
    exact (ht x.property y.property z.property (hQ.isClique hx hy hxy)
      (hQ.isClique hy hz hyz) (hQ.isClique hx hz hxz)).elim
  obtain ⟨C⟩ := (show (G.induce U).Colorable 2 from hb)
  let S : Set V := {x | ∃ hx : x ∈ U, C ⟨x, hx⟩ = 0}
  have hit (Q : Finset V) (hQ : G.IsNClique G.cliqueNum Q) : ∃ x ∈ Q, x ∈ S := by
    obtain ⟨x, hx, hxu, y, hy, hyu, hne⟩ := hh Q hQ
    have hd := C.valid (v := ⟨x, hxu⟩) (w := ⟨y, hyu⟩) (hQ.isClique hx hy hne)
    by_cases he : C ⟨x, hxu⟩ = 0
    · exact ⟨x, hx, hxu, he⟩
    exact ⟨y, hy, hyu, by omega⟩
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨x, -, hx⟩ := hit Q hQ
  refine hp.tight_of_transversal ⟨x, hx⟩ ?_ hit
  rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩ _ hab
  exact C.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab (ea.trans eb.symm)

/-- **Two-join reduction.** For a finite Berge graph whose proper induced subgraphs are perfect, a
`Seam` suffices for tightness. It bounds the size of each wing from below, but has no condition on
components or on wings that are paths. -/
theorem Seam.tight (h : Seam G X Y) (hp : ProperPerfect G) (hg : IsBerge G) : Tight G := by
  obtain ⟨p⟩ := h.paint hp
  obtain ⟨q⟩ := h.flip.paint hp
  obtain ⟨s⟩ := p.slice h
  obtain ⟨t⟩ := q.slice h.flip
  exact hg.tight_of_slice hp (s.U ∪ t.U) (s.no_triangle t h) (s.twice t h)

end HasWeakTwoJoin

end SimpleGraph.Berge
