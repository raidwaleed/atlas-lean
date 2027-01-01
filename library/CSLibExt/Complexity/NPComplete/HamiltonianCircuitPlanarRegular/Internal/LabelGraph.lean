/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Graph instances from a list of labels

A reduction to a graph problem is easier to verify when the vertices have meaningful labels instead
of numbers. Given a list of labels and a test for adjacency, `ofLabels` is the instance whose
vertices are the positions in the list. It is well formed (`wellFormed_ofLabels`), its graph is
isomorphic to the graph that the labels stand for (`iso`), and it can be written in polynomial time
when the list and the test can (`polyRaw_ofLabels`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.LabelGraph

open Cslib.Complexity.PolynomialEncoding
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph)

variable {ι : Type} {vs : List ι} {adj : ι → ι → Bool}

/- The pairs `(p, q)` of positions with `p < q` that carry adjacent labels. -/
def edges (vs : List ι) (adj : ι → ι → Bool) : List (ℕ × ℕ) :=
  vs.zipIdx.flatMap fun u => vs.zipIdx.flatMap fun v =>
    if u.2 < v.2 ∧ adj u.1 v.1 = true then [(u.2, v.2)] else []

/- The instance of a list of labels and a test for adjacency. -/
def ofLabels (vs : List ι) (adj : ι → ι → Bool) : HamiltonianCycleUndirectedInstance :=
  (vs.length, edges vs adj)

private theorem mem_edges {p q : ℕ} : (p, q) ∈ edges vs adj ↔
    ∃ u v, vs[p]? = some u ∧ vs[q]? = some v ∧ p < q ∧ adj u v = true := by
  simp only [edges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨u, _, hu, v, _, hv, h, rfl, rfl⟩
    exact ⟨u, v, hu, hv, h⟩
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨u, p, hu, v, q, hv, h, rfl, rfl⟩

private theorem nodup_edges : (edges vs adj).Nodup := by
  have hz : vs.zipIdx.Pairwise fun a b => a.2 ≠ b.2 :=
    List.pairwise_map.mp (List.zipIdx_map_snd 0 vs ▸ List.nodup_range')
  refine List.nodup_flatMap.mpr ⟨fun u _ => List.nodup_flatMap.mpr ⟨fun v _ => ?_,
    hz.imp fun hab e he he' => hab ?_⟩, hz.imp fun hab e he he' => hab ?_⟩
  · split_ifs <;> simp
  · simp only [List.mem_ite_nil_right, List.mem_singleton] at he he'
    exact (Prod.mk.inj (he.2.symm.trans he'.2)).2
  · simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at he he'
    obtain ⟨_, -, -, rfl⟩ := he
    obtain ⟨_, -, -, h⟩ := he'
    exact (Prod.mk.inj h).1

theorem wellFormed_ofLabels (h : 0 < vs.length) :
    HamiltonianCycleUndirected.WellFormed (ofLabels vs adj) := by
  refine ⟨h, nodup_edges, fun ⟨p, q⟩ he => ?_⟩
  obtain ⟨u, v, hu, hv, hlt, -⟩ := mem_edges.mp he
  refine ⟨(List.getElem?_eq_some_iff.mp hu).1, (List.getElem?_eq_some_iff.mp hv).1, hlt.ne,
    fun he' => ?_⟩
  obtain ⟨-, -, -, -, hlt', -⟩ := mem_edges.mp he'
  exact lt_asymm hlt hlt'

/- The graph of the instance is isomorphic to every graph `G` whose vertices have the labels of the
list, one each, such that the test describes adjacency in `G`. -/
noncomputable def iso {V : Type} {G : SimpleGraph V} (hd : vs.Nodup) {label : V → ι}
    (hl : Function.Injective label) (hm : ∀ a, a ∈ vs ↔ a ∈ Set.range label)
    (hG : ∀ u v, G.Adj u v ↔ adj (label u) (label v) = true) : Graph (ofLabels vs adj) ≃g G :=
  let e : Fin vs.length ≃ V := open Classical in
    ((hd.getEquiv vs).trans (Equiv.subtypeEquivRight hm)).trans (Equiv.ofInjective label hl).symm
  have he (p : Fin vs.length) : vs[p.val]? = some (label (e p)) := by
    rw [List.getElem?_eq_getElem p.isLt]
    exact congrArg some (Equiv.apply_ofInjective_symm hl ⟨vs[p.val], _⟩).symm
  show Cslib.Complexity.Karp.edgeGraph vs.length (edges vs adj) ≃g G from
  { e with
    map_rel_iff' := fun {p q} => by
      change G.Adj (e p) (e q) ↔ (SimpleGraph.fromRel _).Adj p q
      rw [SimpleGraph.fromRel_adj, mem_edges, mem_edges]
      simp only [he, Option.some.injEq]
      constructor
      · intro h
        have hne : p ≠ q := fun hpq => h.ne (congrArg e hpq)
        rcases lt_or_gt_of_ne hne with hl | hl
        exacts [⟨hne, .inl ⟨_, _, rfl, rfl, hl, (hG _ _).mp h⟩⟩,
          ⟨hne, .inr ⟨_, _, rfl, rfl, hl, (hG _ _).mp h.symm⟩⟩]
      · rintro ⟨-, ⟨_, _, rfl, rfl, -, h⟩ | ⟨_, _, rfl, rfl, -, h⟩⟩
        exacts [(hG _ _).mpr h, ((hG _ _).mpr h).symm] }

variable {α : Type} [BitstringEncoding α] [BitstringEncoding ι]

theorem polyRaw_ofLabels {vs : α → List ι} {adj : α → ι → ι → Bool} (hv : PolyRaw vs)
    (ha : PolyRaw fun p : α × ι × ι => adj p.1 p.2.1 p.2.2) :
    PolyRaw fun a => ofLabels (vs a) (adj a) := by
  unfold ofLabels edges
  fun_prop

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.LabelGraph
