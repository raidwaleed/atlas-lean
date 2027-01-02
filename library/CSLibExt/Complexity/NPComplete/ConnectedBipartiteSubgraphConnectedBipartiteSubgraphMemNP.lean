/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED BIPARTITE SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT25] BIPARTITE SUBGRAPH, whose
comment says that the problem stays NP-complete when the subgraph has to be connected;
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 13 and the closing remark of Section 4).
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# CONNECTED BIPARTITE SUBGRAPH belongs to NP

This module proves `connectedBipartiteSubgraph_mem_NP`.

For an instance `(n, E, K)` the verifier checks well-formedness and reads a list of `n` records,
one colour bit and one natural-number rank per vertex. It keeps **all** edges whose endpoints
have different colours. There must be at least `K` such edges, vertex `0` must exist, and every
other vertex must have a neighbour of smaller rank along a kept edge. Following decreasing ranks
then connects every vertex to `0`.

Conversely, given a well-formed instance and a connected bipartite spanning subgraph with at
least `K` edges, take a proper two-colouring and the distances to `0` in that subgraph. All its
edges are kept. Connectivity gives `n ≤ 2 |E| + 1`, so this choice gives an accepted certificate
of at most quadratic encoded length in the instance encoding length. The verifier loops over
the record list's length, not the value of the binary vertex count. `mem_NP_of_polyRaw` handles
decoding the instance and certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-!
# CONNECTED BIPARTITE SUBGRAPH

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |E|`. QUESTION: is there a subset
`E' ⊆ E` with `|E'| ≥ K` such that `G' = (V, E')` is connected and bipartite?

This is BIPARTITE SUBGRAPH (Garey and Johnson [GT25], on `main` as the equivalent
`MaxCutDefs`) with the connectivity requirement of the [GT25] comment, credited to
[Yannakakis, 1978b]. Yannakakis (1978) proves the edge-deletion "bipartite" (simple max cut)
problem NP-complete (Theorem 13) and closes Section 4 by noting that the edge-deletion problems
for the properties treated there stay NP-complete with a connectivity requirement; the
remaining graph of an edge-deletion problem is `(V, E')`, so the connectivity requirement is on
the spanning subgraph. It is in NP: `E'` is a certificate (a connected `(V, E')` needs
`|V| ≤ |E| + 1`, so instances with more vertices can be rejected at once although `|V|` is binary).

`E'` is a sublist of the edge list; under `WellFormed` the edge list has no duplicate edges in
either orientation, so the sublist's length is `|E'|` and the edge list's length is `|E|`.
`G' = (V, E')` is `edgeGraph n E'` on all `n` vertices; "connected" is Mathlib's
`SimpleGraph.Connected` and "bipartite" Mathlib's `SimpleGraph.IsBipartite` (2-colorable).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

/-! ### The check on decoded data -/

/-- A list of colour bits and ranks indexed by vertex number. -/
private abbrev Certificate := List (Bool × ℕ)

/-- The endpoints have different colour bits, using `false` for missing records. -/
private def bipOk (R : Certificate) (e : ℕ × ℕ) : Bool :=
  !decide ((R.getD e.1 (false, 0)).1 = (R.getD e.2 (false, 0)).1)

/-- Accept a well-formed instance and a record list when there is one record per vertex,
vertex `0` exists, at least `K` edges cross the colour classes, and each other vertex has a
lower-ranked neighbour along a crossing edge. -/
private def check (z : ConnectedBipartiteSubgraphInstance × Certificate) : Bool :=
  let n := z.1.1
  let E := z.1.2.1
  let K := z.1.2.2
  let R := z.2
  let S := E.filter (bipOk R)
  let V := List.range R.length
  decide (R.length = n) && decide (0 < n) && decide (E.dedup = E) &&
    (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ E)) && decide (0 < K) && !decide (S.length < K) &&
    V.all fun v => decide (v = 0) || V.any fun u =>
      decide ((R.getD u (false, 0)).2 < (R.getD v (false, 0)).2) &&
        (decide ((v, u) ∈ S) || decide ((u, v) ∈ S))

private theorem polyCheck : PolyRaw check := by
  unfold check bipOk
  fun_prop

private theorem check_iff (n K : ℕ) (E : List (ℕ × ℕ)) (R : Certificate) :
    check ((n, E, K), R) = true ↔
      R.length = n ∧ 0 < n ∧ WellFormed (n, E, K) ∧ K ≤ (E.filter (bipOk R)).length ∧
      ∀ v < n, v = 0 ∨ ∃ u < n, (R.getD u (false, 0)).2 < (R.getD v (false, 0)).2 ∧
        ((v, u) ∈ E.filter (bipOk R) ∨ (u, v) ∈ E.filter (bipOk R)) := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.dedup_eq_self, List.all_eq_true,
    List.any_eq_true, List.mem_range, not_lt, and_assoc]
  refine and_congr_right fun h => ?_
  rw [h]
  exact ⟨fun ⟨hn, hd, he, hk, hl, hp⟩ =>
    ⟨hn, hd, he, hk, hl.trans (List.length_filter_le _ _), hl, hp⟩,
    fun ⟨hn, hd, he, hk, _, hl, hp⟩ => ⟨hn, hd, he, hk, hl, hp⟩⟩

/-! ### Soundness -/

/-- A passing list of records gives a well-formed instance and a connected bipartite spanning
subgraph with at least the requested number of edges. -/
private theorem check_sound (i : ConnectedBipartiteSubgraphInstance) (R : Certificate)
    (h : check (i, R) = true) : WellFormed i ∧ ConnectedBipartiteSubgraphFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hn, hw, hk, hp⟩ := (check_iff n K E R).mp h
  let S := E.filter (bipOk R)
  refine ⟨hw, S, List.filter_sublist, hk, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let ρ : Fin n := ⟨0, hn⟩
    refine ⟨ρ, fun v => ?_⟩
    induction v using (measure fun v : Fin n => (R.getD v.val (false, 0)).2).wf.induction with
    | h v ih =>
      rcases hp v.val v.isLt with hv | ⟨u, hu, hlt, he⟩
      · rw [show v = ρ from Fin.ext hv]
      · have hne : v.val ≠ u := by rintro rfl; exact lt_irrefl _ hlt
        have ha : (edgeGraph n S).Adj v ⟨u, hu⟩ := ⟨fun e => hne (congrArg Fin.val e), he⟩
        exact (ih ⟨u, hu⟩ hlt).trans ha.symm.reachable
  · let colour (v : Fin n) : Fin 2 := if (R.getD v.val (false, 0)).1 then 1 else 0
    have diff (a b : Fin n) (he : (a.val, b.val) ∈ S) : colour a ≠ colour b := by
      have key : ∀ x y : Bool, (!decide (x = y)) = true →
          (if x then (1 : Fin 2) else 0) ≠ (if y then 1 else 0) := by decide
      exact key _ _ (List.mem_filter.mp he).2
    refine ⟨SimpleGraph.Coloring.mk colour fun {a b} hab => ?_⟩
    exact hab.2.elim (diff a b) (fun hba => (diff b a hba).symm)

/-! ### Completeness -/

/-- A connected spanning subgraph forces every vertex other than a root to be an endpoint of an
edge, so `n ≤ 2 |es| + 1`. -/
private theorem vertex_bound {n : ℕ} {es : List (ℕ × ℕ)} (hc : (edgeGraph n es).Connected) :
    n ≤ 2 * es.length + 1 := by
  classical
  obtain ⟨r⟩ := hc.nonempty
  let endpoints := (es.flatMap fun e => [e.1, e.2]).toFinset
  have endpoint_of_adj (u v : Fin n) (h : (edgeGraph n es).Adj u v) :
      v.val ∈ endpoints := by
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at h
    change v.val ∈ (es.flatMap fun e => [e.1, e.2]).toFinset
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases h.2 with h | h
    · exact ⟨(u.val, v.val), h, Or.inr rfl⟩
    · exact ⟨(v.val, u.val), h, Or.inl rfl⟩
  have cover : (Finset.univ : Finset (Fin n)).image Fin.val ⊆ insert r.val endpoints := by
    intro v hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases he : v = r
    · simp [he]
    · apply Finset.mem_insert_of_mem
      have hs := SimpleGraph.mem_support_of_reachable he (hc v r)
      obtain ⟨u, hu⟩ := (SimpleGraph.mem_support _).mp hs
      exact endpoint_of_adj u v hu.symm
  have hcard := Finset.card_le_card cover
  have he : endpoints.card ≤ 2 * es.length := by
    calc
      endpoints.card ≤ (es.flatMap fun e => [e.1, e.2]).length :=
        List.toFinset_card_le _
      _ = 2 * es.length := by
        induction es with
        | nil => simp
        | cons e es ih => simp; omega
  have hins := Finset.card_insert_le r.val endpoints
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- A well-formed instance with a connected bipartite spanning subgraph of at least `K` edges
has an accepted certificate of encoded length at most `12 (m + 1)²`, where `m` is the length
of the canonical instance encoding. -/
private theorem check_complete (i : ConnectedBipartiteSubgraphInstance)
    (hw : WellFormed i) (hf : ConnectedBipartiteSubgraphFeasible i) :
    ∃ R : Certificate, check (i, R) = true ∧ (bitEncode R).length ≤
      12 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨es, hsub, hKes, hc, ⟨col⟩⟩ := hf
  dsimp only at hsub hKes hc col
  have hn := Fin.pos_iff_nonempty.mpr hc.nonempty
  let ρ : Fin n := ⟨0, hn⟩
  let record (v : Fin n) := (decide (col v = 1), (edgeGraph n es).dist v ρ)
  let R := List.ofFn record
  have hR : R.length = n := List.length_ofFn
  have get (v : ℕ) (hv : v < n) : R.getD v (false, 0) = record ⟨v, hv⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [hR])]
    exact List.getElem_ofFn _
  -- Every edge of the original witness survives the colour test.
  have keep : es.filter (bipOk R) = es := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨a, b, c, -⟩ := hw.1.2 e (hsub.subset he)
    have hadj : (edgeGraph n es).Adj ⟨e.1, a⟩ ⟨e.2, b⟩ :=
      ⟨fun h => c (congrArg Fin.val h), Or.inl he⟩
    have key : ∀ x y : Fin 2, x ≠ y → (!decide (decide (x = 1) = decide (y = 1))) = true :=
      by decide
    rw [bipOk, get e.1 a, get e.2 b]
    exact key _ _ (col.valid hadj)
  have hs := hsub.filter (bipOk R)
  rw [keep] at hs
  refine ⟨R, (check_iff n K E R).mpr ⟨hR, hn, hw, hKes.trans hs.length_le, ?_⟩, ?_⟩
  · -- The first step of a shortest walk to the root decreases the rank.
    intro v hv
    by_cases h0 : v = 0
    · exact Or.inl h0
    right
    have step (w : Fin n) (hne : w ≠ ρ) : ∃ u, (edgeGraph n es).Adj w u ∧
        (edgeGraph n es).dist u ρ < (edgeGraph n es).dist w ρ := by
      obtain ⟨p, hp⟩ := (hc.preconnected w ρ).exists_walk_length_eq_dist
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ u _ hadj q =>
        rw [SimpleGraph.Walk.length_cons] at hp
        exact ⟨u, hadj, (SimpleGraph.dist_le q).trans_lt (hp ▸ Nat.lt_succ_self _)⟩
    obtain ⟨u, ha, hlt⟩ := step ⟨v, hv⟩ fun h => h0 (congrArg Fin.val h)
    refine ⟨u.val, u.isLt, ?_, ha.2.imp (fun h => hs.subset h) (fun h => hs.subset h)⟩
    rw [get u.val u.isLt, get v hv]
    exact hlt
  · -- The chosen ranks are lengths of simple paths on `n` vertices.
    have hsize : ∀ p ∈ R, (bitEncode p).length ≤ n + 3 := by
      intro p hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨q, hq, hd⟩ := (hc.preconnected v ρ).exists_path_of_dist
      have hlt := hq.length_lt_natCard
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hd] at hlt
      have hbits := Nat.size_le.mpr (hlt.trans n.lt_two_pow_self)
      simp only [record, PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_cons,
        List.length_nil, BinaryNatEncoding.length_bitEncode]
      omega
    have hE : E.length ≤ (bitEncode (n, E, K)).length :=
      (PolyRaw.length_le_encode_list E).trans ((PolyRaw.length_encode_fst_le (E, K)).trans
        (PolyRaw.length_encode_snd_le (n, E, K)))
    have hb : n ≤ 2 * (bitEncode (n, E, K)).length + 1 := by
      have := vertex_bound hc
      have := hsub.length_le
      omega
    refine (PolyRaw.length_encode_list_le R (n + 3) hsize).trans ?_
    rw [hR]
    nlinarith [Nat.mul_le_mul hb hb]

/-- **CONNECTED BIPARTITE SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedBipartiteSubgraph_mem_NP :
    connectedBipartiteSubgraphDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hE := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hE' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ConnectedBipartiteSubgraphFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hE polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hE' polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
    ?_ polyCheck check_sound (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := ConnectedBipartiteSubgraphInstance) x <;>
      simp [connectedBipartiteSubgraphDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete i hw hf

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
