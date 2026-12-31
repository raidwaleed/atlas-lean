/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FreeConnexQueries
public import CSLibExt.Databases.GeneralizedHypertreeDecompositions
import Mathlib.Basic.Finite.Sum

/-!
# Generalized hypertreewidth at most one and join trees

The hypergraph of a conjunctive query has the variables of the query as vertices and the variable
sets of its body atoms as hyperedges. A query is acyclic (`Query.IsAcyclic`) if its distinct body
atoms, each with its variable set, have a join tree: a tree on them in which every variable shared
by two nodes occurs in every node on the path between them. For a query with at least one body atom,
this module proves that the generalized hypertreewidth is at most one if and only if the query is
acyclic.

## Main results

* `Cslib.Databases.GeneralizedHypertreewidth.generalizedHypertreewidth_le_one_iff_hasJoinTree`:
  let `H` be a hypergraph with finitely many vertices whose hyperedges are the members of a family
  of finite sets with a finite nonempty index type. Then `H` has generalized hypertreewidth at most
  one if and only if the family has a join tree.
* `Cslib.Databases.ConjunctiveQueries.WithConstants.Query.mem_GHW_one_iff_isAcyclic`: a query with
  a nonempty body lies in `GHW(1)` if and only if it is acyclic.
* `Cslib.Databases.ConjunctiveQueries.WithConstants.Query.GHW_one_characterization`: the previous
  equivalence, together with three further statements for every query. The query is acyclic if and
  only if its distinct hyperedges have a join tree. If no body atom contains a variable, then the
  generalized hypertreewidth is zero. If the body is empty, then the generalized hypertreewidth is
  zero, there is no hyperedge, and the query is not acyclic.

## Implementation notes

A join tree gives a decomposition with the same tree, whose bag at each node is the set at that
node, covered by that one hyperedge. Conversely, take a decomposition of width at most one. Each set
of the family is a hyperedge, so it lies in some bag: attach it as a new leaf to a node with such a
bag. Each old bag is empty or lies in one hyperedge, so it lies in the set of some leaf, and by the
path condition also in the set at the next node on the path to that leaf. Contracting the old node
into that neighbour keeps the path condition, and contracting the old nodes one after the other
leaves a join tree on the leaves.

## References

* [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
  (Definitions 18.2 and 18.4, pp. 152–154, and Proposition 22.3, p. 185)][arenas2022databasetheory]
  (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.GeneralizedHypertreewidth

open Set
open Cslib.Databases.AcyclicSchema (HasJoinTree)

variable {M N A : Type*}

/-- A tree `T` on `M` such that, for each `v`, the nodes `x` with `v ∈ sch x` induce a preconnected
subgraph. For a family of finite sets this is the path condition of `HasJoinTree`
(`hasJoinTree_iff`). -/
private def IsJoinTreeOf (sch : M → Set A) (T : SimpleGraph M) : Prop :=
  T.IsTree ∧ ∀ v, (T.induce {x | v ∈ sch x}).Preconnected

/-- In a tree `T` with `IsJoinTreeOf sch T`, an element of the sets at both ends of a path lies in
the set at every node on the path. -/
private theorem IsJoinTreeOf.mem_of_mem_support {sch : M → Set A} {T : SimpleGraph M}
    (h : IsJoinTreeOf sch T) {i j k : M} (p : T.Walk i j) (hp : p.IsPath) {v : A}
    (hi : v ∈ sch i) (hj : v ∈ sch j) (hk : k ∈ p.support) : v ∈ sch k := by
  classical
  obtain ⟨w⟩ := h.2 v ⟨i, hi⟩ ⟨j, hj⟩
  let q : T.Walk i j := w.map (SimpleGraph.Embedding.induce _).toHom
  have hpq : p = q.toPath := congrArg Subtype.val
    ((h.1.isAcyclic.subsingleton_path i j).elim ⟨p, hp⟩ q.toPath)
  have hq : k ∈ q.support := q.support_toPath_subset_support (hpq ▸ hk)
  have hsupp : q.support = w.support.map Subtype.val := SimpleGraph.Walk.support_map _ _
  rw [hsupp, List.mem_map] at hq
  obtain ⟨⟨s, hs⟩, -, rfl⟩ := hq
  exact hs

/-- A family of finite sets has a join tree if and only if some tree on its index type satisfies
`IsJoinTreeOf`. -/
private theorem hasJoinTree_iff [DecidableEq A] (sch : N → Finset A) :
    HasJoinTree sch ↔ ∃ T, IsJoinTreeOf (fun i => (sch i : Set A)) T := by
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, ?_⟩
    rintro v ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨p, hp⟩ := (hT.connected i j).exists_isPath
    exact ⟨p.induce _ fun k hk => h i j p hp k hk (Finset.mem_inter.mpr ⟨hi, hj⟩)⟩
  · rintro ⟨T, h⟩
    refine ⟨T, h.1, fun i j p hp k hk v hv => ?_⟩
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    exact h.mem_of_mem_support p hp (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hk

/-- A map that sends adjacent vertices to vertices joined by a walk preserves reachability. -/
private theorem reachable_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (hf : ∀ a b, G.Adj a b → G'.Reachable (f a) (f b)) {a b : V} (h : G.Reachable a b) :
    G'.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- **Contraction.** Let `T` be a finite tree with `IsJoinTreeOf sch T`. If the set at a node `s` is
contained in the set at a neighbour `t`, then contracting the edge `st` into `t` leaves a tree on
the nodes other than `s` that satisfies `IsJoinTreeOf` for their sets. -/
private theorem IsJoinTreeOf.exists_contract [Finite M] {sch : M → Set A} {T : SimpleGraph M}
    (h : IsJoinTreeOf sch T) {s t : M} (hst : T.Adj s t) (hsub : sch s ⊆ sch t) :
    ∃ T' : SimpleGraph {x // x ≠ s}, IsJoinTreeOf (fun x => sch x.1) T' := by
  classical
  let φ : M → {x // x ≠ s} := fun x => if hx : x = s then ⟨t, hst.ne'⟩ else ⟨x, hx⟩
  have hφs : φ s = ⟨t, hst.ne'⟩ := by simp [φ]
  have hφ (x : {x // x ≠ s}) : φ x.1 = x := by simp [φ, x.2]
  let T' : SimpleGraph {x // x ≠ s} :=
    { Adj := fun x y => x ≠ y ∧ ∃ a b, T.Adj a b ∧ φ a = x ∧ φ b = y
      symm := ⟨by
        rintro x y ⟨hne, a, b, hab, ha, hb⟩
        exact ⟨hne.symm, b, a, hab.symm, hb, ha⟩⟩
      loopless := ⟨fun x hx => hx.1 rfl⟩ }
  have hadj (a b : M) (hab : T.Adj a b) (hne : φ a ≠ φ b) : T'.Adj (φ a) (φ b) :=
    ⟨hne, a, b, hab, rfl, rfl⟩
  have hconn : T'.Connected := by
    have : Nonempty {x // x ≠ s} := ⟨⟨t, hst.ne'⟩⟩
    refine ⟨fun x y => ?_⟩
    rw [← hφ x, ← hφ y]
    refine reachable_map φ (fun a b hab => ?_) (h.1.connected x.1 y.1)
    by_cases hne : φ a = φ b
    · rw [hne]
    · exact (hadj a b hab hne).reachable
  refine ⟨T', SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩, fun v => ?_⟩
  · refine le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one
    have hsubE : T'.edgeSet ⊆ Sym2.map φ '' (T.edgeSet \ {s(s, t)}) := by
      intro e
      induction e with
      | _ x y =>
        rintro ⟨hne, a, b, hab, rfl, rfl⟩
        refine ⟨s(a, b), ⟨hab, fun he => hne ?_⟩, rfl⟩
        have hφt : φ t = ⟨t, hst.ne'⟩ := hφ ⟨t, hst.ne'⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφs, hφt]
        · rw [hφs, hφt]
    have h1 : T'.edgeSet.ncard ≤ T.edgeSet.ncard - 1 := by
      rw [← Set.ncard_sdiff_singleton_of_mem (show s(s, t) ∈ T.edgeSet from hst)]
      exact (Set.ncard_le_ncard hsubE (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have h2 := (SimpleGraph.isTree_iff_connected_and_card.mp h.1).2
    have h3 : 0 < T.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(s, t), hst⟩
    have h4 : Nat.card {x // x ≠ s} + 1 = Nat.card M := by
      have := Fintype.ofFinite M
      have : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨s⟩
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ne_eq]
      omega
    change T'.edgeSet.ncard + 1 ≤ _
    change T.edgeSet.ncard + 1 = _ at h2
    omega
  · have hmem (x : M) (hx : v ∈ sch x) : v ∈ sch (φ x).1 := by
      by_cases hxs : x = s
      · subst hxs; rw [hφs]; exact hsub hx
      · rw [hφ ⟨x, hxs⟩]; exact hx
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have key := reachable_map (G' := T'.induce {x | v ∈ sch x.1})
      (fun z : {x | v ∈ sch x} => (⟨φ z.1, hmem _ z.2⟩ : {x : {x // x ≠ s} | v ∈ sch x.1}))
      (fun a b hab => ?_) (h.2 v ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    · simpa only [hφ] using key
    · by_cases hne : φ a.1 = φ b.1
      · simp only [hne]; exact .rfl
      · exact SimpleGraph.Adj.reachable (hadj a.1 b.1 hab hne)

/-- Let `T` be a tree with `IsJoinTreeOf sch T`. If the set at a node `s` is contained in the set at
another node `j`, then it is contained in the set at some neighbour of `s`, namely the next node on
the path to `j`. -/
private theorem IsJoinTreeOf.exists_adj_subset {sch : M → Set A} {T : SimpleGraph M}
    (h : IsJoinTreeOf sch T) {s j : M} (hsj : j ≠ s) (hsub : sch s ⊆ sch j) :
    ∃ t, T.Adj s t ∧ sch s ⊆ sch t := by
  obtain ⟨p, hp⟩ := (h.1.connected s j).exists_isPath
  cases p with
  | nil => exact absurd rfl hsj
  | @cons _ t _ hadj q =>
    exact ⟨t, hadj, fun v hv => h.mem_of_mem_support _ hp hv (hsub hv) (by simp)⟩

/-- Relabelling the nodes of a tree along a bijection preserves `IsJoinTreeOf`. -/
private theorem IsJoinTreeOf.comap {sch : M → Set A} {T : SimpleGraph M}
    (h : IsJoinTreeOf sch T) (e : N ≃ M) : IsJoinTreeOf (fun x => sch (e x)) (T.comap e) := by
  let φ : T.comap e ≃g T := SimpleGraph.Iso.comap e T
  refine ⟨φ.isTree_iff.mpr h.1, fun v => ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have key := reachable_map (G' := (T.comap e).induce {x | v ∈ sch (e x)})
    (fun z : {x | v ∈ sch x} => (⟨e.symm z.1, by
      rw [mem_ofPred_eq, e.apply_symm_apply]; exact z.2⟩ : {x | v ∈ sch (e x)}))
    (fun a b hab => ?_) (h.2 v ⟨e x, hx⟩ ⟨e y, hy⟩)
  · simpa only [Equiv.symm_apply_apply] using key
  · refine SimpleGraph.Adj.reachable ?_
    simpa using hab

/-- Let `T` be a finite tree with `IsJoinTreeOf sch T`, and let `f` be an injective map into its
nodes. If the set at each node outside the range of `f` is contained in the set at some node of the
range, then some tree satisfies `IsJoinTreeOf` for the family `sch ∘ f`: contract the nodes outside
the range one after the other. -/
private theorem exists_isJoinTreeOf_comp (n : ℕ) : ∀ {M : Type*} [Finite M] {sch : M → Set A}
    {T : SimpleGraph M} (_ : IsJoinTreeOf sch T) (f : N → M) (_ : Function.Injective f)
    (_ : Nat.card M = n) (_ : ∀ s ∉ range f, ∃ j, sch s ⊆ sch (f j)),
    ∃ T' : SimpleGraph N, IsJoinTreeOf (fun x => sch (f x)) T' := by
  induction n with
  | zero =>
    intro M _ sch T h f _ hM _
    have := h.1.connected.nonempty
    exact absurd hM Nat.card_pos.ne'
  | succ n ih =>
    intro M _ sch T h f hf hM hK
    by_cases hs : Function.Surjective f
    · exact ⟨_, h.comap (Equiv.ofBijective f ⟨hf, hs⟩)⟩
    · obtain ⟨s, hs⟩ : ∃ s, s ∉ range f := by
        simpa [Function.Surjective] using hs
      have hne (j : N) : f j ≠ s := fun hj => hs ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hK s hs
      obtain ⟨t, hst, hsub⟩ := h.exists_adj_subset (hne j) hj
      obtain ⟨T', hT'⟩ := h.exists_contract hst hsub
      refine ih hT' (fun j => ⟨f j, hne j⟩) (fun a b hab => hf (congrArg Subtype.val hab)) ?_ ?_
      · have := Fintype.ofFinite M
        classical
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          ne_eq] at hM ⊢
        omega
      · rintro ⟨x, hx⟩ hxr
        exact hK x fun ⟨j, hj⟩ => hxr ⟨j, Subtype.ext hj⟩

/-- Let `T` be a finite tree with `IsJoinTreeOf bag T`, and let `sch` be a finite family of sets. If
each `sch i` is contained in the bag at a node `g i` of `T`, then attaching to `g i` a new leaf with
the set `sch i`, for every `i`, gives a tree that satisfies `IsJoinTreeOf` for the bags and the sets
of the family together. -/
private theorem IsJoinTreeOf.exists_attach [Finite M] [Finite N] {bag : M → Set A}
    {T : SimpleGraph M} (h : IsJoinTreeOf bag T) {sch : N → Set A} (g : N → M)
    (hg : ∀ i, sch i ⊆ bag (g i)) :
    ∃ T' : SimpleGraph (M ⊕ N), IsJoinTreeOf (Sum.elim bag sch) T' := by
  let T' : SimpleGraph (M ⊕ N) :=
    { Adj := fun x y => (∃ a b, T.Adj a b ∧ x = .inl a ∧ y = .inl b) ∨
        (∃ i, x = .inr i ∧ y = .inl (g i)) ∨ ∃ i, x = .inl (g i) ∧ y = .inr i
      symm := ⟨by
        rintro x y (⟨a, b, hab, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact Or.inl ⟨b, a, hab.symm, rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)⟩
      loopless := ⟨by
        rintro x (⟨a, b, hab, rfl, hb⟩ | ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩)
        · exact hab.ne (Sum.inl.inj hb)
        · simp at hi
        · simp at hi⟩ }
  have hll {a b : M} (hab : T.Adj a b) : T'.Adj (.inl a) (.inl b) :=
    Or.inl ⟨a, b, hab, rfl, rfl⟩
  have hrl (i : N) : T'.Adj (.inr i) (.inl (g i)) := Or.inr (Or.inl ⟨i, rfl, rfl⟩)
  let ρ : M ⊕ N → M := Sum.elim id g
  have hconn : T'.Connected := by
    have : Nonempty (M ⊕ N) := h.1.connected.nonempty.map Sum.inl
    have hρ (x : M ⊕ N) : T'.Reachable x (.inl (ρ x)) := by
      rcases x with a | i
      · exact .rfl
      · exact (hrl i).reachable
    exact ⟨fun x y => ((hρ x).trans (reachable_map Sum.inl (fun _ _ hab => (hll hab).reachable)
      (h.1.connected (ρ x) (ρ y)))).trans (hρ y).symm⟩
  refine ⟨T', SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩, fun v => ?_⟩
  · refine le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one
    have hsubE : T'.edgeSet ⊆ Sym2.map Sum.inl '' T.edgeSet ∪
        range fun i => s(Sum.inr i, Sum.inl (g i)) := by
      intro e
      induction e with
      | _ x y =>
        rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact Or.inl ⟨s(a, b), hab, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inr ⟨i, Sym2.eq_swap⟩
    have h1 : T'.edgeSet.ncard ≤ T.edgeSet.ncard + Nat.card N :=
      (Set.ncard_le_ncard hsubE (Set.toFinite _)).trans <| (Set.ncard_union_le _ _).trans <|
        add_le_add (Set.ncard_image_le (Set.toFinite _)) (by
          rw [← Set.image_univ, ← Set.ncard_univ]
          exact Set.ncard_image_le (Set.toFinite _))
    have h2 := (SimpleGraph.isTree_iff_connected_and_card.mp h.1).2
    change T'.edgeSet.ncard + 1 ≤ _
    change T.edgeSet.ncard + 1 = _ at h2
    rw [Nat.card_sum]
    omega
  · have hρ (x : M ⊕ N) (hx : v ∈ Sum.elim bag sch x) : v ∈ bag (ρ x) := by
      rcases x with a | i
      · exact hx
      · exact hg i hx
    have hto (x : {x | v ∈ Sum.elim bag sch x}) :
        (T'.induce {x | v ∈ Sum.elim bag sch x}).Reachable x ⟨.inl (ρ x.1), hρ x.1 x.2⟩ := by
      obtain ⟨a | i, hx⟩ := x
      · exact .rfl
      · exact SimpleGraph.Adj.reachable (hrl i)
    intro x y
    exact ((hto x).trans (reachable_map (G' := T'.induce {x | v ∈ Sum.elim bag sch x})
      (fun z : {x | v ∈ bag x} => (⟨.inl z.1, z.2⟩ : {x | v ∈ Sum.elim bag sch x}))
      (fun a b hab => SimpleGraph.Adj.reachable (hll hab))
      (h.2 v ⟨ρ x.1, hρ x.1 x.2⟩ ⟨ρ y.1, hρ y.1 y.2⟩))).trans (hto y).symm

/-- **Generalized hypertreewidth at most one and join trees.** Let `H` be a hypergraph with finitely
many vertices, and let `sch` be a family of finite sets, with a finite nonempty index type, whose
members are exactly the hyperedges of `H`; a hyperedge may occur more than once in the family. Then
`H` has generalized hypertreewidth at most one if and only if `sch` has a join tree
(`Cslib.Databases.AcyclicSchema.HasJoinTree`): a tree on the index type in which every element
shared by the sets at two nodes lies in the set at every node on the path between them.

The index type has to be nonempty because a tree has at least one node.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
(2022), Proposition 22.3, p. 185 (not read; unverified). The form for an indexed family of
hyperedges is derived here. -/
theorem generalizedHypertreewidth_le_one_iff_hasJoinTree [Finite N] [Nonempty N] [DecidableEq A]
    {H : Hypergraph A} (hH : H.vertexSet.Finite) (sch : N → Finset A)
    (hsch : H.edgeSet = range fun i => (sch i : Set A)) :
    generalizedHypertreewidth H ≤ 1 ↔ HasJoinTree sch := by
  rw [hasJoinTree_iff]
  constructor
  · intro hw
    obtain ⟨D, hD⟩ := (generalizedHypertreewidth_isLeast H hH).1
    have hbag (v : A) : (D.tree.induce {s | v ∈ D.bag s}).Preconnected := by
      by_cases hv : v ∈ H.vertexSet
      · exact D.connected v hv
      · exact fun x => absurd (D.bag_subset_vertexSet _ x.2) hv
    have hcov (s : Fin D.nodeCount) : ∃ i, D.bag s ⊆ sch i := by
      have hcard : (D.edgeCover s).card ≤ 1 :=
        (Finset.le_sup (f := fun s => (D.edgeCover s).card) (Finset.mem_univ s)).trans
          (hD.le.trans hw)
      have hsub := D.bag_subset_sUnion_edgeCover s
      rcases (D.edgeCover s).eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · rw [h0, Finset.coe_empty, sUnion_empty] at hsub
        exact ⟨Classical.arbitrary N, hsub.trans (empty_subset _)⟩
      · obtain ⟨i, hi⟩ : e ∈ range fun i => (sch i : Set A) :=
          hsch ▸ D.edgeCover_subset_edgeSet s he
        refine ⟨i, hsub.trans (sUnion_subset fun f hf => ?_)⟩
        rw [Finset.card_le_one.mp hcard f hf e he]
        exact hi.ge
    choose g hg using fun i => D.edge_subset_bag (sch i) (hsch ▸ mem_range_self i)
    obtain ⟨T, hT⟩ := IsJoinTreeOf.exists_attach (bag := D.bag) ⟨D.isTree, hbag⟩ g hg
    refine exists_isJoinTreeOf_comp _ hT Sum.inr Sum.inr_injective rfl ?_
    rintro (s | i) hs
    · exact hcov s
    · exact absurd ⟨i, rfl⟩ hs
  · rintro ⟨T, hT⟩
    let e := Finite.equivFin N
    have hT' := hT.comap e.symm
    let D : GeneralizedHypertreeDecomposition H :=
      { nodeCount := Nat.card N
        tree := T.comap e.symm
        isTree := hT'.1
        bag := fun s => sch (e.symm s)
        bag_subset_vertexSet := fun s =>
          Hypergraph.subset_vertexSet_of_mem_edgeSet (hsch ▸ mem_range_self _)
        edgeCover := fun s => {(sch (e.symm s) : Set A)}
        edgeCover_subset_edgeSet := fun s => by
          rw [Finset.coe_singleton, singleton_subset_iff, hsch]
          exact mem_range_self _
        edge_subset_bag := fun f hf => by
          rw [hsch] at hf
          obtain ⟨i, rfl⟩ := hf
          exact ⟨e i, by simp⟩
        connected := fun v _ => hT'.2 v
        bag_subset_sUnion_edgeCover := fun s => by simp }
    have hle : D.width ≤ 1 := Finset.sup_le fun s _ => (Finset.card_singleton _).le
    exact (Nat.sInf_le (show D.width ∈ widthValues H from ⟨D, rfl⟩)).trans hle

end Cslib.Databases.GeneralizedHypertreewidth

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

open Set
open Cslib.Databases.GeneralizedHypertreewidth
open Cslib.Databases.AcyclicSchema (HasJoinTree)

/-- The hyperedges of `Q.hypergraph` are the variable sets of the atoms in `Q.atoms`. -/
private theorem edgeSet_hypergraph_eq_range (Q : Query) :
    Q.hypergraph.edgeSet =
      range fun a : Q.atoms => ((a.val.2.flatMap Term.vars).toFinset : Set ℕ) := by
  ext e
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, List.mem_toFinset.mpr ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, List.mem_toFinset.mp a.2, rfl⟩

/-- **Conjunctive queries in `GHW(1)` and acyclic queries.** A conjunctive query `Q` whose body has
at least one atom has generalized hypertreewidth at most one if and only if it is acyclic
(`Query.IsAcyclic`), that is, its distinct body atoms, each with the set of its variables, have a
join tree.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
(2022), Definitions 18.2 and 18.4, pp. 152–154, and Proposition 22.3, p. 185 (not read;
unverified). -/
theorem Query.mem_GHW_one_iff_isAcyclic {Q : Query} (hQ : Q.body ≠ []) :
    Q ∈ GHW 1 ↔ Q.IsAcyclic := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hQ
  have : Nonempty Q.atoms := ⟨⟨a, List.mem_toFinset.mpr ha⟩⟩
  exact generalizedHypertreewidth_le_one_iff_hasJoinTree (Finset.finite_toSet _) _
    (edgeSet_hypergraph_eq_range Q)

/-- A query with an empty body is not acyclic: a tree has at least one node. -/
private theorem not_isAcyclic_of_body_eq_nil {Q : Query} (hQ : Q.body = []) : ¬ Q.IsAcyclic := by
  rintro ⟨T, hT, -⟩
  obtain ⟨a⟩ := hT.connected.nonempty
  exact absurd a.2 (by simp [Query.atoms, hQ])

/-- A query is acyclic if and only if its set of distinct hyperedges has a join tree. -/
private theorem isAcyclic_iff_hasJoinTree_hyperedges (Q : Query) :
    Q.IsAcyclic ↔ HasJoinTree
      fun e : Q.atoms.image fun a => (a.2.flatMap Term.vars).toFinset => e.val := by
  by_cases hQ : Q.body = []
  · refine iff_of_false (not_isAcyclic_of_body_eq_nil hQ) ?_
    rintro ⟨T, hT, -⟩
    obtain ⟨e⟩ := hT.connected.nonempty
    exact absurd e.2 (by simp [Query.atoms, hQ])
  · rw [← Q.mem_GHW_one_iff_isAcyclic hQ]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hQ
    have : Nonempty (Q.atoms.image fun a => (a.2.flatMap Term.vars).toFinset) :=
      ⟨⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)⟩⟩
    refine generalizedHypertreewidth_le_one_iff_hasJoinTree (Finset.finite_toSet _) _ ?_
    rw [edgeSet_hypergraph_eq_range]
    ext e
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨_, Finset.mem_image_of_mem _ a.2⟩, rfl⟩
    · rintro ⟨⟨e, he⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact ⟨⟨a, ha⟩, rfl⟩

/-- A query whose atoms have no variables has generalized hypertreewidth zero: the decomposition
with one node, the empty bag and no covering hyperedge has width zero. -/
private theorem generalizedHypertreewidth_eq_zero {Q : Query}
    (hQ : ∀ a ∈ Q.body, a.2.flatMap Term.vars = []) : Q.generalizedHypertreewidth = 0 := by
  let D : GeneralizedHypertreeDecomposition Q.hypergraph :=
    { nodeCount := 1
      tree := ⊥
      isTree := .of_subsingleton
      bag := fun _ => ∅
      bag_subset_vertexSet := fun _ => empty_subset _
      edgeCover := fun _ => ∅
      edgeCover_subset_edgeSet := fun _ => by simp
      edge_subset_bag := by
        rintro e ⟨a, ha, rfl⟩
        exact ⟨0, by simp [hQ a ha]⟩
      connected := fun _ _ => .of_subsingleton
      bag_subset_sUnion_edgeCover := fun _ => empty_subset _ }
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨D, by
    simp [GeneralizedHypertreeDecomposition.width, D]⟩)

/-- **Generalized hypertreewidth at most one, acyclicity and queries without variables.** For every
conjunctive query `Q`, the following four statements hold.

* If the body of `Q` has at least one atom, then `Q` has generalized hypertreewidth at most one if
  and only if `Q` is acyclic (`Query.IsAcyclic`).
* `Q` is acyclic if and only if the hyperedges of its hypergraph have a join tree. Here the nodes
  are the distinct sets of variables of the body atoms, so atoms with the same variables give one
  node, and in the tree every variable shared by two hyperedges lies in every hyperedge on the path
  between them. The nodes in the definition of `Query.IsAcyclic` are the distinct atoms instead.
* If no body atom of `Q` contains a variable, then `Q` has generalized hypertreewidth zero. The
  body may be empty, and the head may contain variables.
* If the body of `Q` is empty, then `Q` has generalized hypertreewidth zero, its hypergraph has no
  hyperedge, and `Q` is not acyclic, since a tree has at least one node.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
(2022), Definitions 18.2 and 18.4, pp. 152–154, and Proposition 22.3, p. 185 (not read;
unverified). All four statements are proved here. -/
theorem Query.GHW_one_characterization (Q : Query) :
    (Q.body ≠ [] → (Q ∈ GHW 1 ↔ Q.IsAcyclic)) ∧
      (Q.IsAcyclic ↔ HasJoinTree
        fun e : Q.atoms.image fun a => (a.2.flatMap Term.vars).toFinset => e.val) ∧
      ((∀ a ∈ Q.body, a.2.flatMap Term.vars = []) → Q.generalizedHypertreewidth = 0) ∧
      (Q.body = [] →
        Q.generalizedHypertreewidth = 0 ∧ Q.hypergraph.edgeSet = ∅ ∧ ¬ Q.IsAcyclic) := by
  refine ⟨Q.mem_GHW_one_iff_isAcyclic, isAcyclic_iff_hasJoinTree_hyperedges Q,
    generalizedHypertreewidth_eq_zero, fun hQ => ⟨?_, ?_, not_isAcyclic_of_body_eq_nil hQ⟩⟩
  · exact generalizedHypertreewidth_eq_zero (by simp [hQ])
  · simp [Query.hypergraph, hQ]

end Cslib.Databases.ConjunctiveQueries.WithConstants
