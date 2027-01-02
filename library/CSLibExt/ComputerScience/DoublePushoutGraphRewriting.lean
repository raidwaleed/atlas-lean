/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import CSLibExt.AutomatedReasoning.AbstractReductionSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.Finset.Basic
import Cslib.Foundations.Relation.Termination
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Double-pushout graph rewriting

Double-pushout rewriting of finite labeled directed multigraphs, with termination
and cyclicity interpreted through the existing abstract reduction system relations.

## Main results

* `double_pushout_graph_rewriting_characterizations`: a match satisfies the gluing condition exactly
  when it extends to a double pushout; direct derivations, defined by deletion and disjoint
  addition, are the double pushouts; termination excludes infinite derivations; cyclic systems do
  not terminate, and some nonterminating system is not cyclic.

## Implementation notes

`AddsItems` describes a square of sets, and a square of graphs whose first leg is injective is a
pushout exactly when it is an `AddsItems` square on vertices and on edges
(`isPushout_iff_addsItems`). One direction checks the universal property. The other builds such a
square with numbered carriers over the given span and compares it with the given pushout. For the
left square of a rule application the same condition says that the square commutes, the match
satisfies the gluing condition and the retained graph is obtained by deletion
(`isPushout_left_iff`).

The nonterminating system that is not cyclic has one rule, which adds an isolated vertex. It applies
to every graph and increases the number of vertices.

## References

* D. Plump, *Termination of graph rewriting is undecidable*, Fundamenta Informaticae 33(2),
  201–209 (1998), https://doi.org/10.3233/FI-1998-33204.
-/

@[expose] public section

namespace MathlibExt.ComputerScience.DoublePushoutGraphRewritingWanted

open CategoryTheory

/-- A finite directed multigraph over vertex and edge alphabets `Fin v` and `Fin e`.
Finite carriers are numbered; no condition excludes loops or parallel edges. -/
structure Graph (v e : ℕ) where
  vertexCount : ℕ
  edgeCount : ℕ
  edges : MetaMathlibExt.LabeledDigraph (Fin vertexCount) (Fin edgeCount) (Fin e)
  vertexLabel : Fin vertexCount → Fin v

/-- A morphism preserves sources, targets, vertex labels and edge labels. -/
@[ext]
structure Hom {v e : ℕ} (G H : Graph v e) where
  vertex : Fin G.vertexCount → Fin H.vertexCount
  edge : Fin G.edgeCount → Fin H.edgeCount
  source_eq : ∀ x, H.edges.src (edge x) = vertex (G.edges.src x)
  target_eq : ∀ x, H.edges.tgt (edge x) = vertex (G.edges.tgt x)
  vertexLabel_eq : ∀ x, H.vertexLabel (vertex x) = G.vertexLabel x
  edgeLabel_eq : ∀ x, H.edges.label (edge x) = G.edges.label x

/-- The identity graph morphism. -/
def Hom.id {v e : ℕ} (G : Graph v e) : Hom G G where
  vertex := fun x => x
  edge := fun x => x
  source_eq _ := rfl
  target_eq _ := rfl
  vertexLabel_eq _ := rfl
  edgeLabel_eq _ := rfl

/-- Composition of graph morphisms. -/
def Hom.comp {v e : ℕ} {G H J : Graph v e} (f : Hom G H) (g : Hom H J) : Hom G J where
  vertex := g.vertex ∘ f.vertex
  edge := g.edge ∘ f.edge
  source_eq x := by rw [Function.comp_apply, g.source_eq, f.source_eq]; rfl
  target_eq x := by rw [Function.comp_apply, g.target_eq, f.target_eq]; rfl
  vertexLabel_eq x := by rw [Function.comp_apply, g.vertexLabel_eq, f.vertexLabel_eq]
  edgeLabel_eq x := by rw [Function.comp_apply, g.edgeLabel_eq, f.edgeLabel_eq]

instance graphCategory (v e : ℕ) : Category (Graph v e) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

/-- An inclusion exhibits its domain, through its image, as a subgraph with restricted maps. -/
def Inclusion {v e : ℕ} {G H : Graph v e} (f : G ⟶ H) : Prop :=
  Function.Injective f.vertex ∧ Function.Injective f.edge

/-- A rule is a span with injective interface inclusions. -/
structure Rule (v e : ℕ) where
  left : Graph v e
  interface : Graph v e
  right : Graph v e
  leftInclusion : interface ⟶ left
  rightInclusion : interface ⟶ right
  left_injective : Inclusion leftInclusion
  right_injective : Inclusion rightInclusion

/-- Matched items outside the matched interface are deleted. -/
def Deleted {I L G : Type} (k : I → L) (f : L → G) : Set G :=
  Set.range f \ Set.range (f ∘ k)

/-- Distinct identified items must both be in the interface. -/
def Identification {I L G : Type} (k : I → L) (f : L → G) : Prop :=
  ∀ x y, x ≠ y → f x = f y → x ∈ Set.range k ∧ y ∈ Set.range k

/-- Edges outside the matched edge image avoid deleted vertices. -/
def Dangling {v e : ℕ} (r : Rule v e) {G : Graph v e} (f : r.left ⟶ G) : Prop :=
  ∀ x, x ∉ Set.range f.edge →
    G.edges.src x ∉ Deleted r.leftInclusion.vertex f.vertex ∧
    G.edges.tgt x ∉ Deleted r.leftInclusion.vertex f.vertex

/-- A match `f` of a rule's left graph satisfies the gluing condition when it satisfies the dangling
condition and the identification condition holds for its vertex map and, separately, for its edge
map. -/
def Gluing {v e : ℕ} (r : Rule v e) {G : Graph v e} (f : r.left ⟶ G) : Prop :=
  Dangling r f ∧ Identification r.leftInclusion.vertex f.vertex ∧
    Identification r.leftInclusion.edge f.edge

/-- The retained subgraph contains exactly the items not deleted by the match. -/
def Deletion {v e : ℕ} (r : Rule v e) {G D : Graph v e}
    (f : r.left ⟶ G) (d : D ⟶ G) : Prop :=
  Inclusion d ∧
    (∀ x, x ∈ Set.range d.vertex ↔ x ∉ Deleted r.leftInclusion.vertex f.vertex) ∧
    (∀ x, x ∈ Set.range d.edge ↔ x ∉ Deleted r.leftInclusion.edge f.edge)

/-- For maps `k : I → R`, `a : I → D`, `b : D → H` and `c : R → H`: `b` is injective, so retained
items stay distinct; fresh right-hand items (those outside the image of `k`) are disjoint from
retained items and from each other; interface items are attached through the interface map
(`c (k i) = b (a i)`), and the two images cover the result. -/
def AddsItems {I R D H : Type} (k : I → R) (a : I → D) (b : D → H) (c : R → H) : Prop :=
  Function.Injective b ∧
    (∀ i, c (k i) = b (a i)) ∧
    (∀ x, c x ∈ Set.range b ↔ x ∈ Set.range k) ∧
    (∀ x y, c x = c y → x = y ∨ (x ∈ Set.range k ∧ y ∈ Set.range k)) ∧
    (∀ z, z ∈ Set.range b ∨ z ∈ Set.range c)

/-- Disjoint addition of vertices and edges, with incidence and labels preserved by morphisms. -/
def Addition {v e : ℕ} (r : Rule v e) {D H : Graph v e}
    (a : r.interface ⟶ D) (b : D ⟶ H) (c : r.right ⟶ H) : Prop :=
  AddsItems r.rightInclusion.vertex a.vertex b.vertex c.vertex ∧
    AddsItems r.rightInclusion.edge a.edge b.edge c.edge

/-- A rule `r` directly derives `H` from `G` through a match `f` of its left graph in `G` that
satisfies the gluing condition: a graph `D` with morphisms `a` from the interface and `d : D → G`,
where the left inclusion followed by `f` equals `a` followed by `d`, is the retained subgraph
(deletion of the matched noninterface items), and morphisms `b` from `D` and `c` from the right
graph into a graph `J` add the fresh right-hand items (addition); `H` may be any graph isomorphic to
`J`. -/
def DirectlyDerives {v e : ℕ} (r : Rule v e) (G H : Graph v e) : Prop :=
  ∃ f : r.left ⟶ G, Gluing r f ∧
    ∃ (D J : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G)
      (b : D ⟶ J) (c : r.right ⟶ J),
      r.leftInclusion ≫ f = a ≫ d ∧ Deletion r f d ∧
        Addition r a b c ∧ Nonempty (J ≅ H)

/-- `G` and `H` are related by a double pushout of a rule `r` when there are a match `f` of its left
graph in `G`, a graph `D` and morphisms `a` from the interface to `D`, `d : D → G`, `b : D → H` and
`c` from the right graph to `H` such that the square formed by the left inclusion, `a`, `f` and `d`
and the square formed by the right inclusion, `a`, `c` and `b` are both pushouts in the category of
finite labeled directed multigraphs, including their colimit universal properties. -/
def DoublePushout {v e : ℕ} (r : Rule v e) (G H : Graph v e) : Prop :=
  ∃ (f : r.left ⟶ G) (D : Graph v e) (a : r.interface ⟶ D)
    (d : D ⟶ G) (b : D ⟶ H) (c : r.right ⟶ H),
    IsPushout r.leftInclusion a f d ∧ IsPushout r.rightInclusion a c b

/-- A rewriting system consists of finite alphabets and a finite set of rules. -/
structure System (v e : ℕ) where
  rules : Finset (Rule v e)

/-- A system step applies one of its rules. -/
def Step {v e : ℕ} (s : System v e) (G H : Graph v e) : Prop :=
  ∃ r ∈ s.rules, DirectlyDerives r G H

/-- Cyclicity is a positive-length derivation returning to an isomorphic graph. -/
def Cyclic {v e : ℕ} (s : System v e) : Prop :=
  ∃ G H : Graph v e, Relation.TransGen (Step s) G H ∧ Nonempty (G ≅ H)

/-! ### Item sets -/

section Items

variable {I R D H X : Type} {k : I → R} {a : I → D} {b : D → H} {c : R → H}

/-- Two maps that agree on the interface extend to a common map on the target of an `AddsItems`
square. -/
private theorem AddsItems.exists_desc (h : AddsItems k a b c) (g : R → X) (m : D → X)
    (hgm : ∀ i, g (k i) = m (a i)) :
    ∃ u : H → X, (∀ x, u (c x) = g x) ∧ ∀ y, u (b y) = m y := by
  obtain ⟨hb, hcomm, hrange, hident, hcover⟩ := h
  have key : ∀ z, ∃ t : X, (∀ x, c x = z → t = g x) ∧ ∀ y, b y = z → t = m y := by
    intro z
    by_cases hz : z ∈ Set.range b
    · obtain ⟨y, rfl⟩ := hz
      refine ⟨m y, fun x hx => ?_, fun y' hy' => congrArg m (hb hy').symm⟩
      obtain ⟨i, rfl⟩ := (hrange x).1 ⟨y, hx.symm⟩
      rw [hgm, hb ((hcomm i).symm.trans hx)]
    · obtain ⟨x, rfl⟩ := (hcover z).resolve_left hz
      refine ⟨g x, fun x' hx' => ?_, fun y hy => (hz ⟨y, hy⟩).elim⟩
      rcases hident x' x hx' with rfl | ⟨-, hx⟩
      · rfl
      · exact (hz ((hrange x).2 hx)).elim
  choose u hu using key
  exact ⟨u, fun x => (hu _).1 x rfl, fun y => (hu _).2 y rfl⟩

/-- An `AddsItems` square stays one when its target is replaced along a bijection. -/
private theorem AddsItems.postcomp (h : AddsItems k a b c) (φ : H ≃ X) :
    AddsItems k a (fun y => φ (b y)) fun x => φ (c x) := by
  obtain ⟨hb, hcomm, hrange, hident, hcover⟩ := h
  refine ⟨φ.injective.comp hb, fun i => congrArg φ (hcomm i), fun x => ?_,
    fun x y hxy => hident x y (φ.injective hxy), fun z => ?_⟩
  · rw [← hrange]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, φ.injective hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg φ hy⟩
  · rcases hcover (φ.symm z) with ⟨y, hy⟩ | ⟨x, hx⟩
    · exact .inl ⟨y, (congrArg φ hy).trans (φ.apply_symm_apply z)⟩
    · exact .inr ⟨x, (congrArg φ hx).trans (φ.apply_symm_apply z)⟩

/-- Every span of maps between finite types with an injective leg `k` has an `AddsItems` square
with finite target. -/
private theorem exists_addsItems [Finite R] [Finite D] (hk : Function.Injective k) (a : I → D) :
    ∃ (P : Type) (_ : Finite P) (b : D → P) (c : R → P), AddsItems k a b c := by
  have hc : ∀ x, ∃ z : D ⊕ {x // x ∉ Set.range k},
      (∀ i, k i = x → z = .inl (a i)) ∧ ∀ hx : x ∉ Set.range k, z = .inr ⟨x, hx⟩ := by
    intro x
    by_cases hx : x ∈ Set.range k
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨.inl (a i), fun j hj => by rw [hk hj], fun hx => (hx ⟨i, rfl⟩).elim⟩
    · exact ⟨.inr ⟨x, hx⟩, fun i hi => (hx ⟨i, hi⟩).elim, fun _ => rfl⟩
  choose c hc using hc
  refine ⟨D ⊕ {x // x ∉ Set.range k}, inferInstance, Sum.inl, c, Sum.inl_injective,
    fun i => (hc _).1 i rfl, fun x => ⟨?_, ?_⟩, fun x y hxy => ?_, fun z => ?_⟩
  · rintro ⟨y, hy⟩
    by_contra hx
    rw [(hc x).2 hx] at hy
    cases hy
  · rintro ⟨i, rfl⟩
    exact ⟨a i, ((hc _).1 i rfl).symm⟩
  · by_cases hx : x ∈ Set.range k <;> by_cases hy : y ∈ Set.range k
    · exact .inr ⟨hx, hy⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [(hc _).1 i rfl, (hc y).2 hy] at hxy
      cases hxy
    · obtain ⟨i, rfl⟩ := hy
      rw [(hc _).1 i rfl, (hc x).2 hx] at hxy
      cases hxy
    · rw [(hc x).2 hx, (hc y).2 hy] at hxy
      exact .inl (congrArg Subtype.val (Sum.inr_injective hxy))
  · rcases z with y | ⟨x, hx⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨x, (hc x).2 hx⟩

/-- A square is an `AddsItems` square exactly when it commutes, the retained items are included
injectively as the complement of the deleted ones, and the identification condition holds. -/
private theorem addsItems_iff_deleted :
    AddsItems k a b c ↔ (∀ i, c (k i) = b (a i)) ∧ Function.Injective b ∧
      (∀ x, x ∈ Set.range b ↔ x ∉ Deleted k c) ∧ Identification k c := by
  constructor
  · rintro ⟨hb, hcomm, hrange, hident, hcover⟩
    refine ⟨hcomm, hb, fun x => ⟨?_, fun hx => ?_⟩,
      fun x y hne hxy => (hident x y hxy).resolve_left hne⟩
    · rintro hx ⟨⟨y, rfl⟩, hy⟩
      obtain ⟨i, rfl⟩ := (hrange y).1 hx
      exact hy ⟨i, rfl⟩
    · refine (hcover x).elim id fun hc => ?_
      by_contra hxb
      exact hx ⟨hc, fun ⟨i, hi⟩ => hxb ⟨a i, (hcomm i).symm.trans hi⟩⟩
  · rintro ⟨hcomm, hb, hrange, hident⟩
    refine ⟨hb, hcomm, fun x => ⟨fun hx => ?_, ?_⟩,
      fun x y hxy => or_iff_not_imp_left.2 fun hne => hident x y hne hxy, fun z => ?_⟩
    · by_contra hk
      refine (hrange _).1 hx ⟨⟨x, rfl⟩, ?_⟩
      rintro ⟨i, hi⟩
      exact hk (hident (k i) x (fun h => hk ⟨i, h⟩) hi).2
    · rintro ⟨i, rfl⟩
      exact ⟨a i, (hcomm i).symm⟩
    · by_cases hz : z ∈ Deleted k c
      · exact .inr hz.1
      · exact .inl ((hrange z).2 hz)

end Items

/-! ### Pushout squares of graphs -/

section Graphs

variable {v e : ℕ} {G H I R D : Graph v e}

/-- Graph morphisms with the same vertex and edge maps are equal. -/
private theorem hom_ext {f g : G ⟶ H} (hv : ∀ x, f.vertex x = g.vertex x)
    (he : ∀ x, f.edge x = g.edge x) : f = g :=
  Hom.ext (funext hv) (funext he)

/-- A commuting square of graphs commutes on vertices. -/
private theorem vertex_eq_of_comm {k : I ⟶ R} {a : I ⟶ D} {b : D ⟶ H} {c : R ⟶ H}
    (h : k ≫ c = a ≫ b) (i : Fin I.vertexCount) :
    c.vertex (k.vertex i) = b.vertex (a.vertex i) :=
  congrFun (congrArg (fun q : I ⟶ H => q.vertex) h) i

/-- A commuting square of graphs commutes on edges. -/
private theorem edge_eq_of_comm {k : I ⟶ R} {a : I ⟶ D} {b : D ⟶ H} {c : R ⟶ H}
    (h : k ≫ c = a ≫ b) (i : Fin I.edgeCount) :
    c.edge (k.edge i) = b.edge (a.edge i) :=
  congrFun (congrArg (fun q : I ⟶ H => q.edge) h) i

/-- The bijection between vertices given by a graph isomorphism. -/
private def isoVertex (i : G ≅ H) : Fin G.vertexCount ≃ Fin H.vertexCount where
  toFun := i.hom.vertex
  invFun := i.inv.vertex
  left_inv := congrFun (congrArg (fun q : G ⟶ G => q.vertex) i.hom_inv_id)
  right_inv := congrFun (congrArg (fun q : H ⟶ H => q.vertex) i.inv_hom_id)

/-- The bijection between edges given by a graph isomorphism. -/
private def isoEdge (i : G ≅ H) : Fin G.edgeCount ≃ Fin H.edgeCount where
  toFun := i.hom.edge
  invFun := i.inv.edge
  left_inv := congrFun (congrArg (fun q : G ⟶ G => q.edge) i.hom_inv_id)
  right_inv := congrFun (congrArg (fun q : H ⟶ H => q.edge) i.inv_hom_id)

/-- A labeled directed multigraph with finite vertex and edge types has a copy with numbered
carriers. -/
private theorem exists_graph (V E : Type) [Finite V] [Finite E] (s t : E → V) (lv : V → Fin v)
    (le : E → Fin e) :
    ∃ (P : Graph v e) (ν : V ≃ Fin P.vertexCount) (ε : E ≃ Fin P.edgeCount),
      (∀ x, P.edges.src (ε x) = ν (s x)) ∧ (∀ x, P.edges.tgt (ε x) = ν (t x)) ∧
        (∀ x, P.vertexLabel (ν x) = lv x) ∧ ∀ x, P.edges.label (ε x) = le x := by
  let ν := Finite.equivFin V
  let ε := Finite.equivFin E
  refine ⟨⟨Nat.card V, Nat.card E, ⟨fun x => ν (s (ε.symm x)), fun x => ν (t (ε.symm x)),
    fun x => le (ε.symm x)⟩, fun x => lv (ν.symm x)⟩, ν, ε, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun y => ν (s y)) (ε.symm_apply_apply x)
  · exact congrArg (fun y => ν (t y)) (ε.symm_apply_apply x)
  · exact congrArg lv (ν.symm_apply_apply x)
  · exact congrArg le (ε.symm_apply_apply x)

/-- Two morphisms that agree on the interface factor through a square of graphs that is an
`AddsItems` square on vertices and on edges. -/
private theorem exists_hom_desc {X : Graph v e} {k : I ⟶ R} {a : I ⟶ D} {b : D ⟶ H} {c : R ⟶ H}
    (hv : AddsItems k.vertex a.vertex b.vertex c.vertex)
    (he : AddsItems k.edge a.edge b.edge c.edge) (g : R ⟶ X) (m : D ⟶ X)
    (hgm : k ≫ g = a ≫ m) : ∃ u : H ⟶ X, c ≫ u = g ∧ b ≫ u = m := by
  obtain ⟨p, hpc, hpb⟩ := hv.exists_desc g.vertex m.vertex (vertex_eq_of_comm hgm)
  obtain ⟨q, hqc, hqb⟩ := he.exists_desc g.edge m.edge (edge_eq_of_comm hgm)
  refine ⟨Hom.mk (G := H) (H := X) p q (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_),
    hom_ext hpc hqc, hom_ext hpb hqb⟩
  · rcases he.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · rw [hqb, m.source_eq, b.source_eq, hpb]
    · rw [hqc, g.source_eq, c.source_eq, hpc]
  · rcases he.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · rw [hqb, m.target_eq, b.target_eq, hpb]
    · rw [hqc, g.target_eq, c.target_eq, hpc]
  · rcases hv.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · rw [hpb, m.vertexLabel_eq, b.vertexLabel_eq]
    · rw [hpc, g.vertexLabel_eq, c.vertexLabel_eq]
  · rcases he.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · rw [hqb, m.edgeLabel_eq, b.edgeLabel_eq]
    · rw [hqc, g.edgeLabel_eq, c.edgeLabel_eq]

/-- A square of graphs that is an `AddsItems` square on vertices and on edges is a pushout. -/
private theorem isPushout_of_addsItems {k : I ⟶ R} {a : I ⟶ D} {b : D ⟶ H} {c : R ⟶ H}
    (hv : AddsItems k.vertex a.vertex b.vertex c.vertex)
    (he : AddsItems k.edge a.edge b.edge c.edge) : IsPushout k a c b := by
  have hdesc (s : Limits.PushoutCocone k a) : ∃ u : H ⟶ s.pt, c ≫ u = s.inl ∧ b ≫ u = s.inr :=
    exists_hom_desc hv he s.inl s.inr s.condition
  choose desc hl hr using hdesc
  refine ⟨⟨hom_ext hv.2.1 he.2.1⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ desc hl hr fun s m hml hmr => ?_⟩⟩
  have h₁ : c ≫ m = c ≫ desc s := hml.trans (hl s).symm
  have h₂ : b ≫ m = b ≫ desc s := hmr.trans (hr s).symm
  refine hom_ext (fun z => ?_) fun z => ?_
  · rcases hv.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact vertex_eq_of_comm h₂ y
    · exact vertex_eq_of_comm h₁ x
  · rcases he.2.2.2.2 z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact edge_eq_of_comm h₂ y
    · exact edge_eq_of_comm h₁ x

/-- Every span of graphs with an injective leg `k` has a square that is an `AddsItems` square on
vertices and on edges. -/
private theorem exists_addsItems_graph {k : I ⟶ R} (hk : Inclusion k) (a : I ⟶ D) :
    ∃ (P : Graph v e) (b : D ⟶ P) (c : R ⟶ P),
      AddsItems k.vertex a.vertex b.vertex c.vertex ∧
        AddsItems k.edge a.edge b.edge c.edge := by
  obtain ⟨V, _, bV, cV, hV⟩ := exists_addsItems hk.1 a.vertex
  obtain ⟨E, _, bE, cE, hE⟩ := exists_addsItems hk.2 a.edge
  obtain ⟨s, hsc, hsb⟩ := hE.exists_desc (fun x => cV (R.edges.src x))
    (fun y => bV (D.edges.src y)) fun i => by
      rw [k.source_eq, a.source_eq]
      exact hV.2.1 _
  obtain ⟨t, htc, htb⟩ := hE.exists_desc (fun x => cV (R.edges.tgt x))
    (fun y => bV (D.edges.tgt y)) fun i => by
      rw [k.target_eq, a.target_eq]
      exact hV.2.1 _
  obtain ⟨lv, hvc, hvb⟩ := hV.exists_desc R.vertexLabel D.vertexLabel fun i => by
    rw [k.vertexLabel_eq, a.vertexLabel_eq]
  obtain ⟨le, hec, heb⟩ := hE.exists_desc R.edges.label D.edges.label fun i => by
    rw [k.edgeLabel_eq, a.edgeLabel_eq]
  obtain ⟨P, ν, ε, hs, ht, hlv, hle⟩ := exists_graph V E s t lv le
  exact ⟨P,
    Hom.mk (G := D) (H := P) (fun y => ν (bV y)) (fun y => ε (bE y))
      (fun y => by rw [hs, hsb]) (fun y => by rw [ht, htb]) (fun y => by rw [hlv, hvb])
      (fun y => by rw [hle, heb]),
    Hom.mk (G := R) (H := P) (fun x => ν (cV x)) (fun x => ε (cE x))
      (fun x => by rw [hs, hsc]) (fun x => by rw [ht, htc]) (fun x => by rw [hlv, hvc])
      (fun x => by rw [hle, hec]),
    hV.postcomp ν, hE.postcomp ε⟩

/-- When `k` is injective, a square of graphs is a pushout exactly when it is an `AddsItems` square
on vertices and on edges. -/
private theorem isPushout_iff_addsItems {k : I ⟶ R} (hk : Inclusion k) {a : I ⟶ D} {b : D ⟶ H}
    {c : R ⟶ H} :
    IsPushout k a c b ↔ AddsItems k.vertex a.vertex b.vertex c.vertex ∧
      AddsItems k.edge a.edge b.edge c.edge := by
  refine ⟨fun h => ?_, fun h => isPushout_of_addsItems h.1 h.2⟩
  obtain ⟨P, b', c', hv, he⟩ := exists_addsItems_graph hk a
  have h' := isPushout_of_addsItems hv he
  let i : P ≅ H := h'.isoIsPushout _ _ h
  have hc : c' ≫ i.hom = c := h'.inl_isoIsPushout_hom _ _ h
  have hb : b' ≫ i.hom = b := h'.inr_isoIsPushout_hom _ _ h
  rw [← hb, ← hc]
  exact ⟨hv.postcomp (isoVertex i), he.postcomp (isoEdge i)⟩

/-- The left square of a rule application is a pushout exactly when it commutes, the match
satisfies the gluing condition and the retained graph is obtained by deletion. -/
private theorem isPushout_left_iff (r : Rule v e) (f : r.left ⟶ G) (a : r.interface ⟶ D)
    (d : D ⟶ G) :
    IsPushout r.leftInclusion a f d ↔
      r.leftInclusion ≫ f = a ≫ d ∧ Gluing r f ∧ Deletion r f d := by
  rw [isPushout_iff_addsItems r.left_injective, addsItems_iff_deleted, addsItems_iff_deleted]
  constructor
  · rintro ⟨⟨hcv, hdv, hrv, hiv⟩, hce, hde, hre, hie⟩
    refine ⟨hom_ext hcv hce, ⟨fun x hx => ?_, hiv, hie⟩, ⟨hdv, hde⟩, hrv, hre⟩
    obtain ⟨y, rfl⟩ := (hre x).2 fun h => hx h.1
    rw [d.source_eq, d.target_eq]
    exact ⟨(hrv _).1 ⟨_, rfl⟩, (hrv _).1 ⟨_, rfl⟩⟩
  · rintro ⟨hw, ⟨-, hiv, hie⟩, ⟨hdv, hde⟩, hrv, hre⟩
    exact ⟨⟨vertex_eq_of_comm hw, hdv, hrv, hiv⟩, edge_eq_of_comm hw, hde, hre, hie⟩

/-- A match that satisfies the gluing condition has a retained subgraph through which the
interface factors. -/
private theorem exists_deletion (r : Rule v e) (f : r.left ⟶ G) (hf : Gluing r f) :
    ∃ (D : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G),
      r.leftInclusion ≫ f = a ≫ d ∧ Deletion r f d := by
  have hends : ∀ x, x ∉ Deleted r.leftInclusion.edge f.edge →
      G.edges.src x ∉ Deleted r.leftInclusion.vertex f.vertex ∧
      G.edges.tgt x ∉ Deleted r.leftInclusion.vertex f.vertex := by
    intro x hx
    by_cases hxf : x ∈ Set.range f.edge
    · obtain ⟨i, rfl⟩ : x ∈ Set.range (f.edge ∘ r.leftInclusion.edge) :=
        by_contra fun h => hx ⟨hxf, h⟩
      rw [Function.comp_apply, f.source_eq, f.target_eq, r.leftInclusion.source_eq,
        r.leftInclusion.target_eq]
      exact ⟨fun h => h.2 ⟨_, rfl⟩, fun h => h.2 ⟨_, rfl⟩⟩
    · exact hf.1 x hxf
  have hav (i) : f.vertex (r.leftInclusion.vertex i) ∉ Deleted r.leftInclusion.vertex f.vertex :=
    fun h => h.2 ⟨i, rfl⟩
  have hae (i) : f.edge (r.leftInclusion.edge i) ∉ Deleted r.leftInclusion.edge f.edge :=
    fun h => h.2 ⟨i, rfl⟩
  obtain ⟨D, ν, ε, hs, ht, hlv, hle⟩ := exists_graph
    {x // x ∉ Deleted r.leftInclusion.vertex f.vertex}
    {x // x ∉ Deleted r.leftInclusion.edge f.edge}
    (fun x => ⟨G.edges.src x.1, (hends x.1 x.2).1⟩) (fun x => ⟨G.edges.tgt x.1, (hends x.1 x.2).2⟩)
    (fun x => G.vertexLabel x.1) (fun x => G.edges.label x.1)
  refine ⟨D,
    Hom.mk (G := r.interface) (H := D) (fun i => ν ⟨_, hav i⟩) (fun i => ε ⟨_, hae i⟩)
      (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_),
    Hom.mk (G := D) (H := G) (fun x => (ν.symm x).1) (fun x => (ε.symm x).1)
      (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_),
    hom_ext (fun i => ?_) (fun i => ?_), ⟨?_, ?_⟩, fun x => ⟨?_, fun hx => ?_⟩,
    fun x => ⟨?_, fun hx => ?_⟩⟩
  · rw [hs]
    exact congrArg ν (Subtype.ext
      ((f.source_eq _).trans (congrArg f.vertex (r.leftInclusion.source_eq i))))
  · rw [ht]
    exact congrArg ν (Subtype.ext
      ((f.target_eq _).trans (congrArg f.vertex (r.leftInclusion.target_eq i))))
  · rw [hlv, f.vertexLabel_eq, r.leftInclusion.vertexLabel_eq]
  · rw [hle, f.edgeLabel_eq, r.leftInclusion.edgeLabel_eq]
  · obtain ⟨x, rfl⟩ := ε.surjective x
    rw [hs, ν.symm_apply_apply, ε.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := ε.surjective x
    rw [ht, ν.symm_apply_apply, ε.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := ν.surjective x
    rw [hlv, ν.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := ε.surjective x
    rw [hle, ε.symm_apply_apply]
  · exact (congrArg Subtype.val (ν.symm_apply_apply ⟨_, hav i⟩)).symm
  · exact (congrArg Subtype.val (ε.symm_apply_apply ⟨_, hae i⟩)).symm
  · exact Subtype.val_injective.comp ν.symm.injective
  · exact Subtype.val_injective.comp ε.symm.injective
  · rintro ⟨y, rfl⟩
    exact (ν.symm y).2
  · exact ⟨ν ⟨x, hx⟩, congrArg Subtype.val (ν.symm_apply_apply ⟨x, hx⟩)⟩
  · rintro ⟨y, rfl⟩
    exact (ε.symm y).2
  · exact ⟨ε ⟨x, hx⟩, congrArg Subtype.val (ε.symm_apply_apply ⟨x, hx⟩)⟩

/-- A match satisfies the gluing condition exactly when it extends to a double pushout. -/
private theorem gluing_iff_exists_isPushout (r : Rule v e) (f : r.left ⟶ G) :
    Gluing r f ↔ ∃ (D H : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G)
      (b : D ⟶ H) (c : r.right ⟶ H),
      IsPushout r.leftInclusion a f d ∧ IsPushout r.rightInclusion a c b := by
  constructor
  · intro hf
    obtain ⟨D, a, d, hw, hd⟩ := exists_deletion r f hf
    obtain ⟨H, b, c, hv, he⟩ := exists_addsItems_graph r.right_injective a
    exact ⟨D, H, a, d, b, c, (isPushout_left_iff r f a d).2 ⟨hw, hf, hd⟩,
      isPushout_of_addsItems hv he⟩
  · rintro ⟨D, -, a, d, -, -, h, -⟩
    exact ((isPushout_left_iff r f a d).1 h).2.1

/-- Direct derivations are the double pushouts. -/
private theorem directlyDerives_iff_doublePushout (r : Rule v e) (G H : Graph v e) :
    DirectlyDerives r G H ↔ DoublePushout r G H := by
  constructor
  · rintro ⟨f, hf, D, J, a, d, b, c, hw, hd, hadd, ⟨i⟩⟩
    exact ⟨f, D, a, d, b ≫ i.hom, c ≫ i.hom, (isPushout_left_iff r f a d).2 ⟨hw, hf, hd⟩,
      isPushout_of_addsItems (hadd.1.postcomp (isoVertex i)) (hadd.2.postcomp (isoEdge i))⟩
  · rintro ⟨f, D, a, d, b, c, hl, hr⟩
    obtain ⟨hw, hf, hd⟩ := (isPushout_left_iff r f a d).1 hl
    exact ⟨f, hf, D, H, a, d, b, c, hw, hd, (isPushout_iff_addsItems r.right_injective).1 hr,
      ⟨Iso.refl H⟩⟩

/-- Steps are closed under isomorphism of the resulting graph. -/
private theorem Step.of_iso {s : System v e} {G H K : Graph v e} (h : Step s G H) (i : H ≅ K) :
    Step s G K := by
  obtain ⟨r, hr, f, hf, D, J, a, d, b, c, hw, hd, hadd, ⟨j⟩⟩ := h
  exact ⟨r, hr, f, hf, D, J, a, d, b, c, hw, hd, hadd, ⟨j ≪≫ i⟩⟩

/-- A cyclic system does not terminate. -/
private theorem Cyclic.not_terminating {s : System v e} (h : Cyclic s) :
    ¬ Relation.Terminating (Step s) := by
  intro ht
  obtain ⟨G, H, hGH, ⟨i⟩⟩ := h
  obtain ⟨K, hGK, hKH⟩ := Relation.TransGen.tail'_iff.1 hGH
  exact ht.to_acyclic.irrefl G (.tail' hGK (hKH.of_iso i.symm))

end Graphs

/-! ### A nonterminating system that is not cyclic -/

/-- The graph with `n` vertices and no edges over a one-letter vertex alphabet. -/
private def discreteGraph (n : ℕ) : Graph 1 0 where
  vertexCount := n
  edgeCount := 0
  edges := ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  vertexLabel _ := 0

/-- The rule that adds an isolated vertex: its left graph and interface are empty and its right
graph is a single vertex. -/
private def freshVertexRule : Rule 1 0 where
  left := discreteGraph 0
  interface := discreteGraph 0
  right := discreteGraph 1
  leftInclusion := Hom.id (discreteGraph 0)
  rightInclusion := Hom.mk (G := discreteGraph 0) (H := discreteGraph 1) (fun x => x.elim0)
    (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0)
  left_injective := ⟨fun x => x.elim0, fun x => x.elim0⟩
  right_injective := ⟨fun x => x.elim0, fun x => x.elim0⟩

/-- The rule that adds an isolated vertex applies to every graph. -/
private theorem exists_directlyDerives_freshVertexRule (G : Graph 1 0) :
    ∃ H, DirectlyDerives freshVertexRule G H := by
  let f : freshVertexRule.left ⟶ G := Hom.mk (G := discreteGraph 0) (H := G) (fun x => x.elim0)
    (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0) (fun x => x.elim0)
  have hdel (x) : x ∉ Deleted freshVertexRule.leftInclusion.vertex f.vertex := by
    rintro ⟨⟨y, -⟩, -⟩
    exact Fin.elim0 y
  have hf : Gluing freshVertexRule f :=
    ⟨fun x _ => ⟨hdel _, hdel _⟩, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  obtain ⟨D, H, a, d, b, c, hl, hr⟩ := (gluing_iff_exists_isPushout _ f).1 hf
  exact ⟨H, (directlyDerives_iff_doublePushout _ G H).2 ⟨f, D, a, d, b, c, hl, hr⟩⟩

/-- Applying the rule that adds an isolated vertex increases the number of vertices. -/
private theorem vertexCount_lt_of_freshVertexRule {G H : Graph 1 0}
    (h : DirectlyDerives freshVertexRule G H) : G.vertexCount < H.vertexCount := by
  obtain ⟨f, -, D, J, a, d, b, c, -, ⟨-, hdv, -⟩, ⟨hb, -⟩, ⟨i⟩⟩ := h
  have hd : Function.Surjective d.vertex := fun x => (hdv x).2 <| by
    rintro ⟨⟨y, -⟩, -⟩
    exact Fin.elim0 y
  have hc : c.vertex (0 : Fin 1) ∉ Set.range b.vertex := fun h => by
    obtain ⟨y, -⟩ := (hb.2.2.1 _).1 h
    exact Fin.elim0 y
  have h₁ : G.vertexCount ≤ D.vertexCount := by simpa using Fintype.card_le_of_surjective _ hd
  have h₂ : D.vertexCount < J.vertexCount := by
    simpa using Fintype.card_lt_of_injective_of_notMem _ hb.1 hc
  have h₃ : J.vertexCount = H.vertexCount := Fin.equiv_iff_eq.1 ⟨isoVertex i⟩
  omega

/-- The system whose only rule adds an isolated vertex is neither terminating nor cyclic. -/
private theorem freshVertexSystem_not_terminating_not_cyclic :
    ¬ Relation.Terminating (Step ⟨{freshVertexRule}⟩) ∧ ¬ Cyclic ⟨{freshVertexRule}⟩ := by
  constructor
  · intro ht
    refine ht.induction (C := fun _ => False) (discreteGraph 0) fun G ih => ?_
    obtain ⟨H, hH⟩ := exists_directlyDerives_freshVertexRule G
    exact ih H ⟨_, Finset.mem_singleton_self _, hH⟩
  · rintro ⟨G, H, hGH, ⟨i⟩⟩
    have hstep {A B : Graph 1 0} (h : Step ⟨{freshVertexRule}⟩ A B) :
        A.vertexCount < B.vertexCount := by
      obtain ⟨r, hr, h⟩ := h
      obtain rfl := Finset.mem_singleton.1 hr
      exact vertexCount_lt_of_freshVertexRule h
    have hlt {B : Graph 1 0} (h : Relation.TransGen (Step ⟨{freshVertexRule}⟩) G B) :
        G.vertexCount < B.vertexCount := by
      induction h with
      | single h => exact hstep h
      | tail _ h ih => exact ih.trans (hstep h)
    exact (hlt hGH).ne (Fin.equiv_iff_eq.1 ⟨isoVertex i⟩)

/-- Double-pushout graph rewriting over finite, possibly empty alphabets and finite graphs.
Numbered carriers represent arbitrary finite label sets and graphs up to isomorphism.
Injective interface morphisms represent subgraph inclusions; matches need not be injective.
A match admits a direct derivation exactly when it satisfies dangling and identification.
Deletion and disjoint addition give exactly the double-pushout derivations. System steps
are the union of rule steps. Termination, using the existing abstract-reduction-system
predicate, excludes every infinite forward derivation from every finite graph. Cyclicity
requires positive length and implies nontermination; some nonterminating system is not cyclic.
The path-swapping example is explanatory context rather than an additional claim here.

Source: Detlef Plump, "Termination of graph rewriting is undecidable",
Fundamenta Informaticae 33(2), 201–209 (1998), Section 2 and Section 4 before Theorem 4.1,
https://doi.org/10.3233/FI-1998-33204;
accepted version: https://eprints.whiterose.ac.uk/id/eprint/243324/. -/
public theorem double_pushout_graph_rewriting_characterizations :
    (∀ (v e : ℕ) (r : Rule v e) (G : Graph v e) (f : r.left ⟶ G),
      Gluing r f ↔ ∃ (D H : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G)
        (b : D ⟶ H) (c : r.right ⟶ H),
        IsPushout r.leftInclusion a f d ∧ IsPushout r.rightInclusion a c b) ∧
    (∀ (v e : ℕ) (r : Rule v e) (G H : Graph v e),
      DirectlyDerives r G H ↔ DoublePushout r G H) ∧
    (∀ (v e : ℕ) (s : System v e),
      Relation.Terminating (Step s) ↔
        ¬ ∃ chain : ℕ → Graph v e, ∀ n, Step s (chain n) (chain (n + 1))) ∧
    (∀ (v e : ℕ) (s : System v e), Cyclic s → ¬ Relation.Terminating (Step s)) ∧
    (∃ (v e : ℕ) (s : System v e), ¬ Relation.Terminating (Step s) ∧ ¬ Cyclic s) := by
  refine ⟨fun _ _ r _ f => gluing_iff_exists_isPushout r f,
    fun _ _ r G H => directlyDerives_iff_doublePushout r G H, fun _ _ _ => ?_,
    fun _ _ _ h => h.not_terminating, 1, 0, _, freshVertexSystem_not_terminating_not_cyclic⟩
  rw [Relation.Terminating.iff_isEmpty_chain]
  exact ⟨fun h ⟨chain, hchain⟩ => h.false ⟨chain, hchain⟩,
    fun h => ⟨fun ⟨chain, hchain⟩ => h ⟨chain, hchain⟩⟩⟩

end MathlibExt.ComputerScience.DoublePushoutGraphRewritingWanted
