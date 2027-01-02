/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS (the
parent problem);
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021
(arXiv:2104.14395), Section 4, Corollary 5 ("STEINER TREE is NP-complete when restricted to
undirected path graphs of diameter at most 3"), and Table 1 (STEINER TREE on UNDIRECTED PATH
graphs: N Thm. 4).
-/
module

public import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs is NP-complete

INSTANCE: an undirected path graph `G = (V, E)`, that is, the vertex intersection graph of a
family of paths in an undirected tree, a set `R ⊆ V` of terminals and a positive integer `K`.
QUESTION: is there a subtree of `G` containing every vertex of `R` and having at most `K` edges?

This is STEINER TREE IN GRAPHS ([ND12], `SteinerTreeWanted`) with unit edge weights, restricted
to undirected path graphs. De Figueiredo, de Melo, Sasaki and Silva prove the unweighted problem
NP-complete for undirected path graphs (Corollary 5, from CONNECTED DOMINATING SET on undirected
path graphs, their Theorem 4, by the transformation of White, Farber and Pulleyblank, which keeps
the graph). Their question bounds the number of Steiner vertices `|S|` by `k`; a tree spanning
`S ∪ R` has `|S| + |R| - 1` edges, so their instance `(G, R, k)` is equivalent to ours with
`K = k + |R| - 1`. The instance (vertex count, weighted edge list, terminals, budget), the parent's
well-formedness and the question (a sub-list of the edges of total weight at most `K` connecting
all terminals; a minimal such edge set is a tree) are the parent's, as in
`SteinerTreeSplitGraphsWanted`; the restriction adds to `WellFormed` that every edge has weight
`1`, that the graph `SteinerTree.Graph i i.2.1` is an undirected path graph, that it has at least
one vertex (`0 < n`: the empty graph has no subtree, as in `SteinerTreeChordalBipartiteWanted`), and
`0 < K` (the source's "positive integer").

"Undirected path graph" is the repository's predicate
`DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph` (also used by
`UndirectedPathGraphHamiltonianCircuitWanted`): for some finite tree `T` (Mathlib's
`SimpleGraph.IsTree`) each vertex `v` has the vertex set `P v` of a path in `T` (a
`SimpleGraph.Walk` with `IsPath`), and distinct vertices are adjacent exactly when their paths
share a vertex of `T`.

Membership in NP holds for STEINER TREE IN GRAPHS, and undirected path graphs are recognized in
polynomial time (Gavril, "A recognition algorithm for the intersection graphs of paths in
trees", Discrete Mathematics 23 (1978), 211-227, doi:10.1016/0012-365X(78)90070-5). Vertices
outside the edge list are isolated; they do not affect membership in the class (an isolated
vertex takes a path consisting of a new leaf of `T`), and an isolated terminal makes the instance
a no-instance unless it is the only terminal, so the check runs on the non-isolated vertices and
the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Both halves of NP-completeness described in `WantedExt/README.md` are proved. Membership in
`Cslib.Complexity.NP` is `steinerTreeUndirectedPathGraphs_mem_NP`, proved in this module.
The polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`) is `satDec_polyManyOneRed_steinerTreeUndirectedPathGraphs`, proved in
`CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness`.
`Cslib.Complexity.NPHard.of_polyManyOneRed`, applied to
`Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into NP-hardness, and
`Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-!
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP

An instance `(n, E, T, K)` is a yes-instance exactly when it is a yes-instance of STEINER TREE IN
GRAPHS, which is in NP (`SteinerTree.steinerTree_mem_NP`), and satisfies `Restricted`: every edge
joins two vertices below `n` and has weight `1`, the graph is an undirected path graph, `0 < n` and
`0 < K`. By `Cslib.Complexity.and_mem_NP` it suffices to certify `Restricted`.

A certificate for `Restricted` is a host-tree model `(R, Q)`. Its check `check` asks that

* `0 < n`, `0 < K`, and every edge joins two vertices below `n` and has weight `1`;
* `R` lists the records `(w, d, p)` of the nodes `w = 0, …, m - 1` of a host tree in this order,
  where `m` is its length, and the record `(w, d, p)` of each node `w ≠ 0` names a parent `p`
  whose own record has a depth below `d`;
* each path record `(v, L)` of `Q` lists distinct nodes below `m`, each joined in the tree to the
  next, so they are the nodes of a path; two path records of distinct vertices share a node exactly
  when some edge joins their vertices; and both ends of every edge have a path record.

Vertices without a path record lie on no edge. In the representation built from a passing model
(`check_sound`), each of them gets its own new node, a leaf joined to the root `0` (when `R` is
empty, the new node of the vertex `0` is the root), so the host tree has `m + n` nodes. The check
requires path records for all edge ends but allows others. For the size bound, `check_complete`
constructs records just for vertex `0` and the edge ends. Conversely (`check_complete`), the vertex
`0` and the edge ends induce an undirected path graph on `k ≤ 2 |E| + 1` vertices, which by
`exists_small_host` has a host tree with at most `4 k` nodes.

The host-tree records and their checks (`recOk`, `treeAdj`, `pathOk`, `meets`) and
`exists_small_host` are those of
`CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP`. The proofs of
`check_sound` and `check_complete` are organized like those of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsMemNP`.

* `polyRaw_check`: the check is a raw polynomial-time map
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) of the instance and the model.
* `steinerTreeUndirectedPathGraphs_mem_NP`: STEINER TREE IN GRAPHS (unit weights) for undirected
  path graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (length_encode_list_le length_encode_prod)
open SteinerTree (SteinerTreeInstance)
open UndirectedPathGraphHamiltonianCircuit (NRec PRec recOk treeAdj pathOk meets exists_small_host
  isTree_of_parent isChain_of_zip zip_of_isChain length_encode_nrec_le)

/-- The edge list of an instance. -/
private abbrev Edges := List (ℕ × ℕ × ℕ)

/-- A host-tree model `(R, Q)`: the node records `R` and the path records `Q`. -/
private abbrev Certificate := List NRec × List PRec

/-- Every edge of the instance `(n, E, T, K)` joins two vertices below `n` and has weight `1`, its
graph is an undirected path graph, `0 < n` and `0 < K`. -/
private def Restricted (i : SteinerTreeInstance) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2 = 1) ∧
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (SteinerTree.Graph i i.2.1) ∧
    0 < i.1 ∧ 0 < i.2.2.2

/-- Some edge of `es` joins `u` and `v`. -/
private def linked (es : Edges) (u v : ℕ) : Bool :=
  es.any fun e => decide (e.1 = u ∧ e.2.1 = v) || decide (e.1 = v ∧ e.2.1 = u)

/-- The path records `P` and `Q` are those of one vertex, or their vertices are joined exactly
when their paths meet. -/
private def cellOk (es : Edges) (P Q : PRec) : Bool :=
  decide (P.1 = Q.1) || (linked es P.1 Q.1 == meets P.2 Q.2)

/-- Some path record belongs to the vertex `a`. -/
private def covered (Ps : List PRec) (a : ℕ) : Bool := Ps.any fun P => decide (P.1 = a)

/-- The check of a host-tree model `(R, Q)` against an instance `(n, E, T, K)`. -/
private def check (z : SteinerTreeInstance × Certificate) : Bool :=
  let (n, es, _, K) := z.1
  let (R, Ps) := z.2
  decide (0 < n) && decide (0 < K) &&
    es.all (fun e => decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 = 1)) &&
    decide (R.map (·.1) = List.range R.length) && R.all (recOk R) && Ps.all (pathOk R.length R) &&
    Ps.all (fun P => Ps.all (cellOk es P)) && es.all fun e => covered Ps e.1 && covered Ps e.2.1

attribute [local fun_prop] PolyRaw.tail PolyRaw.zip in
/-- The check is a raw polynomial-time map of the instance and the model. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check recOk pathOk treeAdj cellOk meets linked covered
  simp only [← List.dedup_eq_self, List.contains_eq_mem, _root_.beq_eq_decide, Bool.decide_and,
    decide_not, ne_eq]
  fun_prop

private theorem graph_adj {i : SteinerTreeInstance} {es : Edges} {u v : Fin i.1} :
    (SteinerTree.Graph i es).Adj u v ↔ u ≠ v ∧ linked es u v = true := by
  simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_map, Prod.mk.injEq, linked, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  grind

/-- **Soundness.** An instance with a passing model satisfies `Restricted`. -/
private theorem check_sound {i : SteinerTreeInstance} {c : Certificate}
    (h : check (i, c) = true) : Restricted i := by
  classical
  obtain ⟨n, es, ts, K⟩ := i
  obtain ⟨R, Ps⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hK⟩, hes⟩, hkeys⟩, hRok⟩, hPok⟩, hcell⟩, hcov⟩ := h
  refine ⟨fun e he => and_assoc.1 (hes e he), ?_, hn, hK⟩
  set m := R.length
  have hkey : ∀ w (hw : w < m), R[w].1 = w := fun w hw => by
    have h := List.getElem_of_eq hkeys (i := w) (by simpa using hw)
    rwa [List.getElem_map, List.getElem_range] at h
  -- The record of each node: that of `R` for the nodes below `m`, and that of a new node, joined
  -- to the root `0` or, when `m = 0`, the root itself, for the others.
  let ρ : ℕ → NRec := fun w => R.getD w (w, (R.headD (0, 0, 0)).2.1 + w, 0)
  have hρ : ∀ σ ∈ R, σ.1 < m ∧ ρ σ.1 = σ := by
    intro σ hσ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
    rw [hkey j hj]
    exact ⟨hj, List.getD_eq_getElem _ _ hj⟩
  have hρ0 : ∀ w, w ≠ 0 → (ρ w).2.2 < m + n ∧ (ρ (ρ w).2.2).2.1 < (ρ w).2.1 := by
    intro w hw
    rcases lt_or_ge w m with hwm | hwm
    · have hw' : ρ w = R[w] := List.getD_eq_getElem _ _ hwm
      have hok := hRok _ (List.getElem_mem hwm)
      simp only [recOk, hkey w hwm, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true] at hok
      obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := hok.resolve_left hw
      rw [hw', ← hσ₁, (hρ σ hσ).2]
      exact ⟨(hρ σ hσ).1.trans_le (by omega), hσ₂⟩
    · have hw' : ρ w = (w, (R.headD (0, 0, 0)).2.1 + w, 0) := List.getD_eq_default _ _ hwm
      have h0 : (ρ 0).2.1 = (R.headD (0, 0, 0)).2.1 := by cases R <;> simp [ρ]
      rw [hw', h0]
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  let r : Fin (m + n) := ⟨0, by omega⟩
  let par : Fin (m + n) → Fin (m + n) := fun a => ⟨(ρ a).2.2 % (m + n), Nat.mod_lt _ (by omega)⟩
  have hpar : ∀ a, a ≠ r → (par a).val = (ρ a).2.2 := fun a ha =>
    Nat.mod_eq_of_lt (hρ0 a fun h => ha (Fin.ext h)).1
  have hdep : ∀ a, a ≠ r → (ρ (par a)).2.1 < (ρ a).2.1 := fun a ha => by
    rw [hpar a ha]
    exact (hρ0 a fun h => ha (Fin.ext h)).2
  let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hT : T.IsTree := isTree_of_parent r par (fun a => (ρ a).2.1) hdep
  have hadj : ∀ (a b : ℕ) (ha : a < m + n) (hb : b < m + n), treeAdj R a b = true →
      T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    have hstep : ∀ σ ∈ R, σ.1 ≠ 0 → ∀ (ha : σ.1 < m + n) (hb : σ.2.2 < m + n),
        T.Adj ⟨σ.1, ha⟩ ⟨σ.2.2, hb⟩ := by
      intro σ hσ h0 ha hb
      have har : (⟨σ.1, ha⟩ : Fin (m + n)) ≠ r := fun h => h0 (congrArg Fin.val h)
      have hp : par ⟨σ.1, ha⟩ = ⟨σ.2.2, hb⟩ := Fin.ext (by rw [hpar _ har, (hρ σ hσ).2])
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => ?_, Or.inl ⟨har, hp⟩⟩
      have := hdep _ har
      rw [hp, ← hab] at this
      exact lt_irrefl _ this
    intro a b ha hb h
    simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨σ, hσ, hσ0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
    · exact hstep σ hσ hσ0 ha hb
    · exact (hstep σ hσ hσ0 hb ha).symm
  -- The path of each vertex: that of a path record, or its new node when it has none.
  have hpath : ∀ v : Fin n, ∃ L : List (Fin (m + n)), (L ≠ [] ∧ L.IsChain T.Adj ∧ L.Nodup) ∧
      ((∃ P ∈ Ps, P.1 = v ∧ (∀ a ∈ P.2, a < m) ∧ ∀ w : Fin (m + n), w ∈ L ↔ w.val ∈ P.2) ∨
        (∀ P ∈ Ps, P.1 ≠ v) ∧ L = [⟨m + v, by omega⟩]) := by
    intro v
    by_cases hv : ∃ P ∈ Ps, P.1 = v
    · obtain ⟨P, hP, hPv⟩ := hv
      have hok := hPok P hP
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hok
      obtain ⟨⟨hnd, hlt⟩, hlen, hch⟩ := hok
      have hne : P.2 ≠ [] := fun h => by simp [h] at hlen
      have hlt' : ∀ a ∈ P.2, a < m + n := fun a ha => (hlt a ha).trans_le (by omega)
      refine ⟨P.2.pmap Fin.mk hlt', ⟨by simpa using hne, ?_, hnd.pmap fun _ _ _ _ h =>
        Fin.mk.inj h⟩, Or.inl ⟨P, hP, hPv, hlt, fun w => ?_⟩⟩
      · exact List.isChain_pmap_of_isChain hadj ((isChain_of_zip (R := fun a b =>
          b = m ∨ treeAdj R a b = true) hne hch).imp_of_mem_imp
            fun a b _ hb h => h.resolve_left (hlt b hb).ne) hlt'
      · simp only [List.mem_pmap]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨w, h, rfl⟩⟩
    · push Not at hv
      exact ⟨_, by simp, Or.inr ⟨hv, rfl⟩⟩
  have hno : ∀ v w, (∀ P ∈ Ps, P.1 ≠ v) → ¬ linked es v w ∧ ¬ linked es w v := by
    intro v w hv
    have hev : ∀ e ∈ es, e.1 ≠ v ∧ e.2.1 ≠ v := fun e he => by
      have hc := hcov e he
      simp only [covered, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨P, hP, hPe⟩, Q, hQ, hQe⟩ := hc
      exact ⟨hPe ▸ hv P hP, hQe ▸ hv Q hQ⟩
    constructor <;> simpa [linked] using fun a b c he => by simp [hev _ he]
  choose L hL hrec using hpath
  refine ⟨m + n, T, hT, fun v => (L v).toFinset, fun v => ⟨_, _,
    SimpleGraph.Walk.ofSupport (L v) (hL v).1 (hL v).2.1, ?_, ?_⟩, fun u v huv => ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
    exact (hL v).2.2
  · rw [SimpleGraph.Walk.support_ofSupport]
  · have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rw [graph_adj, and_iff_right huv]
    simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset]
    rcases hrec u with ⟨P, hP, hPu, hPm, hPL⟩ | ⟨hu, hLu⟩ <;>
      rcases hrec v with ⟨Q, hQ, hQv, hQm, hQL⟩ | ⟨hv, hLv⟩
    · have hc := hcell P hP Q hQ
      simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hPu, hQv] at hc
      rw [hc.resolve_left huv']
      simp only [meets, List.any_eq_true, List.contains_iff_mem, hPL, hQL]
      exact ⟨fun ⟨a, ha, hb⟩ => ⟨⟨a, (hPm a ha).trans_le (by omega)⟩, ha, hb⟩,
        fun ⟨w, hw⟩ => ⟨w, hw⟩⟩
    · refine iff_of_false (hno v u hv).2 ?_
      simp only [hPL, hLv, List.mem_singleton]
      rintro ⟨_, hw, rfl⟩
      exact absurd (hPm _ hw) (by simp)
    · refine iff_of_false (hno u v hu).1 ?_
      simp only [hQL, hLu, List.mem_singleton]
      rintro ⟨_, rfl, hw⟩
      exact absurd (hQm _ hw) (by simp)
    · exact iff_of_false (hno u v hu).1 (by simp [hLu, hLv, huv'])

/-- **Completeness.** An instance that satisfies `Restricted` has a passing model whose encoding has
at most `(16 (N + 1))³` bits, where `N` is the length of the encoding of the instance. -/
private theorem check_complete {i : SteinerTreeInstance} (hi : Restricted i) :
    ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ (16 * ((bitEncode i).length + 1)) ^ 3 := by
  classical
  obtain ⟨n, es, ts, K⟩ := i
  obtain ⟨hes, hupg, hn, hK⟩ := hi
  -- The vertex `0` and the ends of the edges.
  let vs : List ℕ := (0 :: (es.map (·.1) ++ es.map (·.2.1))).dedup
  have hends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2.1 ∈ vs := fun e he => by
    simp only [vs, List.mem_dedup, List.mem_cons, List.mem_append]
    exact ⟨Or.inr (Or.inl (List.mem_map_of_mem he)), Or.inr (Or.inr (List.mem_map_of_mem he))⟩
  have hvslt : ∀ a ∈ vs, a < n := by
    simp only [vs, List.mem_dedup, List.mem_cons, List.mem_append, List.mem_map]
    rintro a (rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    exacts [hn, (hes e he).1, (hes e he).2.1]
  have hk : 0 < vs.length := List.length_pos_of_mem (a := 0) (by simp [vs])
  let f : Fin vs.length → Fin n := fun a => ⟨vs[a], hvslt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := fun a b h =>
    Fin.ext ((List.nodup_dedup _).getElem_inj_iff.1 (congrArg Fin.val h))
  -- They induce an undirected path graph, which has a small host tree.
  obtain ⟨m, hm4, T₀, hT₀, P, hp, hG⟩ := exists_small_host hk
    (G := (SteinerTree.Graph (n, es, ts, K) es).comap f) <| by
      obtain ⟨m, T, hT, P, hp, hG⟩ := hupg
      exact ⟨m, T, hT, fun a => P (f a), fun a => hp (f a), fun a b hab => hG _ _ (hf.ne hab)⟩
  choose a b p hpath hsupp using hp
  have : Nonempty (Fin m) := hT₀.connected.nonempty
  let r : Fin m := ⟨0, Fin.pos_iff_nonempty.2 this⟩
  choose! par hpar using fun w (hw : w ≠ r) => SimpleGraph.exists_parent hT₀.connected hw
  have hdep : ∀ w, w ≠ r → T₀.dist r (par w) < T₀.dist r w := fun w hw => by
    have := (hpar w hw).2
    omega
  have hle : T₀ ≤ SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b := by
    refine (SimpleGraph.isTree_iff_minimal_connected.1 hT₀).2
      (isTree_of_parent r par (T₀.dist r) hdep).connected fun u v huv => ?_
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    exacts [(hpar u hu).1, (hpar v hv).1.symm]
  -- The model.
  let R : List NRec := (List.finRange m).map fun w : Fin m => (w.val, T₀.dist r w, (par w).val)
  let L : Fin vs.length → List ℕ := fun v => (p v).support.map Fin.val
  let Ps : List PRec := (List.finRange vs.length).map fun v => ((f v).val, L v)
  have hRl : R.length = m := by simp [R]
  have hPl : Ps.length = vs.length := by simp [Ps]
  refine ⟨(R, Ps), ?_, ?_⟩
  · have hmemR : ∀ w : Fin m, (w.val, T₀.dist r w, (par w).val) ∈ R := fun w =>
      List.mem_map.2 ⟨w, List.mem_finRange w, rfl⟩
    have htree : ∀ u v : Fin m, T₀.Adj u v → treeAdj R u v = true := by
      intro u v huv
      simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      rcases (hle huv).2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨_, hmemR u, fun h => hu (Fin.ext h), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hmemR v, fun h => hv (Fin.ext h), Or.inr ⟨rfl, rfl⟩⟩
    have hrec : ∀ a ∈ vs, covered Ps a = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      simp only [covered, List.any_eq_true, decide_eq_true_eq]
      exact ⟨_, List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩, rfl⟩
    simp only [check, hRl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨hn, hK⟩, fun e he => and_assoc.2 (hes e he)⟩, by simp [R, Function.comp_def]⟩,
      ?_⟩, ?_⟩, ?_⟩, fun e he => ⟨hrec _ (hends e he).1, hrec _ (hends e he).2⟩⟩
    · intro ρ hρ
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
      by_cases hw : w = r
      · exact Or.inl (by rw [hw])
      · exact Or.inr ⟨_, hmemR (par w), rfl, hdep w hw⟩
    · intro P' hP'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP'
      have hLne : L v ≠ [] := by simp [L]
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨(hpath v).support_nodup.map Fin.val_injective, by simp [L]⟩, by simp [L],
        zip_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true) hLne ?_⟩
      refine List.isChain_append.2 ⟨(List.isChain_map _).2 ((p v).isChain_adj_support.imp
        fun u w huw => Or.inr (htree u w huw)), .singleton _, fun _ _ _ hy => Or.inl ?_⟩
      simpa using hy.symm
    · intro P' hP' Q' hQ'
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hP'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hQ'
      simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine or_iff_not_imp_left.2 fun huv => Bool.eq_iff_iff.2 ?_
      rw [← (graph_adj (i := (n, es, ts, K)) (u := f u) (v := f v)).trans
        (and_iff_right fun h => huv (congrArg Fin.val h))]
      refine (hG u v fun h => huv (by rw [h])).trans ?_
      simp [meets, L, Finset.Nonempty, ← hsupp, Fin.val_inj]
  · -- The size of the model, in terms of a bound `M` on its entries.
    obtain ⟨M, hM⟩ : ∃ M, M = 8 * ((bitEncode (n, es, ts, K)).length + 1) := ⟨_, rfl⟩
    have hvs : vs.length ≤ 2 * es.length + 1 := by
      simpa [two_mul] using
        (List.dedup_sublist (0 :: (es.map (·.1) ++ es.map (·.2.1)))).length_le
    have hN := PolyRaw.length_le_encode_list es
    rw [show (16 * ((bitEncode (n, es, ts, K)).length + 1)) ^ 3 = 8 * M ^ 3 by rw [hM]; ring]
    simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode] at hM ⊢
    have hmM : m ≤ M := by omega
    have h₁ : (bitEncode R).length ≤ M * (2 * (5 * M + 2) + 1) := by
      refine (length_encode_list_le R _ fun ρ hρ => ?_).trans
        (Nat.mul_le_mul_right _ (hRl.trans_le hmM))
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      obtain ⟨q, hq, hlen⟩ := hT₀.connected.exists_path_of_dist r w
      have := hq.length_lt.trans_eq (Fintype.card_fin m)
      exact length_encode_nrec_le _ (w.2.trans_le hmM) (by dsimp only; omega)
        ((par w).2.trans_le hmM)
    have h₂ : (bitEncode Ps).length ≤ M * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1) := by
      refine (length_encode_list_le Ps _ fun P' hP' => ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP'
      have hL := bounded_nat_list_encode_length_le (L v) M
        (by simpa [L] using (hpath v).support_nodup.length_le_card.trans (by simpa using hmM))
        (by simpa [L] using fun (w : Fin m) _ => w.2.trans_le hmM)
      have := Nat.size_le_size (f v).2.le
      simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hM8 : 8 ≤ M := by omega
    linarith [Nat.mul_le_mul_right (M ^ 2) hM8, Nat.mul_le_mul_right M hM8]

/-- **STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeUndirectedPathGraphs_mem_NP :
    steinerTreeUndirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have ce := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have de := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  have h : (fun x => (bitDecode (α := SteinerTreeInstance) x).elim false
      fun i => decide (Restricted i)) ∈ Cslib.Complexity.NP :=
    mem_NP_of_polyRaw (P := Restricted)
      (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cl cn)))
      (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dl dn)))
      (polyCanonical_prod ce (polyCanonical_list (polyCanonical_prod cn cl)))
      (polyDecodable_prod de (polyDecodable_list (polyDecodable_prod dn dl)))
      (fun x => by cases bitDecode (α := SteinerTreeInstance) x <;> simp) polyRaw_check
      (fun _ _ => check_sound) ((16 * (Polynomial.X + 1)) ^ 3) fun i hi => by
        simpa using check_complete hi
  convert Cslib.Complexity.and_mem_NP SteinerTree.steinerTree_mem_NP h using 1
  funext x
  unfold steinerTreeUndirectedPathGraphsDec SteinerTree.steinerTreeDec
  cases bitDecode (α := SteinerTreeInstance) x with
  | none => rfl
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hu, hg, hpos⟩, hf⟩
      exact ⟨⟨hw, hf⟩, fun e he => ⟨(hw.2.1 e he).1, (hw.2.1 e he).2.1, hu e he⟩, hg, hpos⟩
    · rintro ⟨⟨hw, hf⟩, he, hg, hpos⟩
      exact ⟨⟨hw, fun e h => (he e h).2.2, hg, hpos⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
