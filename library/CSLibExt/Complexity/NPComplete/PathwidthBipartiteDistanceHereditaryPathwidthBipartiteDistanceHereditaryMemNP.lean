/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.DistanceHereditary
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Pathwidth of bipartite distance-hereditary graphs belongs to NP

`pathwidthBipartiteDistanceHereditary_mem_NP` writes the problem as the conjunction of
pathwidth on bipartite graphs, which belongs to NP, and a second problem: every edge endpoint
is below the vertex count and the graph is distance-hereditary. For each pair of vertices at
distance two, a certificate for the second problem gives a set separating them after deletion
of their common neighbors. When every edge endpoint is below the vertex count, these cuts exist
exactly when every connected induced subgraph preserves distances. If both conditions hold, some
list of such cuts, each made of edge endpoints, has encoded length polynomial in the encoded
length of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance Graph IsPathDecomposition
  PathwidthChordalGraphsFeasible)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is bipartite
and distance-hereditary, and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).IsBipartite ∧ IsDistanceHereditary (Graph i) ∧ 0 < i.2.2

open Classical in
/-- PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS as a decision problem over bitstrings. -/
noncomputable def pathwidthBipartiteDistanceHereditaryDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

open SimpleGraph
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Geometry

variable {V : Type} {G : SimpleGraph V}

-- An alternative route between the ends of a shortest two-edge walk
-- must visit a common neighbor.
private def Crosses (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → a ≠ c → ¬G.Adj a c →
    ∀ p : G.Walk a c, ∃ z ∈ p.support, G.Adj a z ∧ G.Adj z c

private theorem crosses_of_dist (hd : IsDistanceHereditary G) : Crosses G := by
  intro a b c hab hbc hac hn p
  let S : Set V := {z | z ∈ p.support}
  let u : S := ⟨a, p.start_mem_support⟩
  let v : S := ⟨c, p.end_mem_support⟩
  have conn : (G.induce S).Connected := p.connected_induce_support
  obtain ⟨q, hq⟩ := conn.exists_walk_length_eq_dist u v
  have hl : q.length ≤ 2 := by
    rw [hq, hd S conn]
    exact dist_le (.cons hab (.cons hbc .nil))
  have huv : u ≠ v := fun e => hac (congrArg Subtype.val e)
  have hna : ¬(G.induce S).Adj u v := hn
  suffices ∀ x y : S, ∀ r : (G.induce S).Walk x y, r.length ≤ 2 → x ≠ y →
      ¬(G.induce S).Adj x y → ∃ z : S, G.Adj x z ∧ G.Adj z y by
    obtain ⟨z, hz⟩ := this u v q hl huv hna
    exact ⟨z, z.property, hz⟩
  intro x y r h ne na
  cases r with
  | nil => exact (ne rfl).elim
  | cons hx r =>
    cases r with
    | nil => exact (na hx).elim
    | cons hy r =>
      cases r with
      | nil => exact ⟨_, hx, hy⟩
      | cons => simp [Walk.length_cons] at h

-- A shortest ambient walk can be rerouted one step at a time inside S.
private theorem dist_of_crosses (hc : Crosses G) : IsDistanceHereditary G := by
  intro S conn u v
  have lift : ∀ x y : S, G.dist x y ≤ (G.induce S).dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x y
    exact (dist_le (p.map (Embedding.induce S).toHom)).trans (by rw [Walk.length_map, hp])
  refine le_antisymm ?_ (lift u v)
  suffices ∀ d : ℕ, ∀ x y : V, ∀ (hx : x ∈ S) (hy : y ∈ S), G.dist x y = d →
      (G.induce S).dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ d from this _ _ _ u.2 v.2 rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x y hx hy hd
    obtain ⟨r⟩ := conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let w : G.Walk x y := r.map (Embedding.induce S).toHom
    obtain ⟨p, hp⟩ := w.reachable.exists_walk_length_eq_dist
    cases p with
    | nil => simp
    | cons hxb p =>
      cases p with
      | nil =>
        rw [dist_eq_one_iff_adj.mpr (show (G.induce S).Adj ⟨x, hx⟩ ⟨_, hy⟩ from hxb)]
        simp only [Walk.length_cons, Walk.length_nil] at hp
        omega
      | @cons _ c y hbc t =>
        simp only [Walk.length_cons] at hp
        have hxc : x ≠ c := by
          rintro rfl
          have := dist_le t
          omega
        have hna : ¬G.Adj x c := by
          intro e
          have := dist_le (Walk.cons e t)
          simp only [Walk.length_cons] at this
          omega
        obtain ⟨z, hz, hxz, hzc⟩ := hc _ _ _ hxb hbc hxc hna (w.append t.reverse)
        have hzs : z ∈ S := by
          rcases (Walk.mem_support_append_iff ..).mp hz with hz | hz
          · change z ∈ (r.map (Embedding.induce S).toHom).support at hz
            rw [Walk.support_map] at hz
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
            exact a.property
          · rw [Walk.support_reverse, List.mem_reverse] at hz
            classical
            have he := dist_le (Walk.cons hxz (t.dropUntil z hz))
            have := t.length_dropUntil_le_length hz
            simp only [Walk.length_cons] at he
            omega
        have hzy := dist_le (Walk.cons hzc t)
        simp only [Walk.length_cons] at hzy
        have hz' := ih _ (by omega) z y hzs hy rfl
        have ht := conn.dist_triangle (u := ⟨x, hx⟩) (v := ⟨z, hzs⟩) (w := ⟨y, hy⟩)
        rw [dist_eq_one_iff_adj.mpr (show (G.induce S).Adj ⟨x, hx⟩ ⟨z, hzs⟩ from hxz)] at ht
        omega

end Geometry

private abbrev Edges := List (ℕ × ℕ)
private abbrev Cuts := List (List ℕ)

private def vertices (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private abbrev Link (E : Edges) (u v : ℕ) : Prop :=
  ¬u = v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private abbrev Boundary (E : Edges) (a c : ℕ) (s : List ℕ) : Prop :=
  a ∈ s ∧ ¬c ∈ s ∧ ∀ u ∈ vertices E, ∀ v ∈ vertices E,
    u ∈ s ∧ Link E u v → v ∈ s ∨ (Link E a v ∧ Link E v c)

private abbrev Valid (E : Edges) (ss : Cuts) : Prop :=
  ∀ a ∈ vertices E, ∀ c ∈ vertices E, ∀ b ∈ vertices E,
    Link E a b ∧ Link E b c ∧ ¬a = c ∧ ¬Link E a c → ∃ s ∈ ss, Boundary E a c s

section Certificates

variable {i : PathwidthChordalGraphsInstance}

private theorem link_iff {u v : Fin i.1} :
    Link i.2.1 u v ↔ (Graph i).Adj u v := by
  change (¬u.val = v.val) ∧ _ ↔ u ≠ v ∧ _
  rw [Fin.val_inj]

private theorem both_mem {E : Edges} {u v : ℕ} (h : Link E u v) :
    u ∈ vertices E ∧ v ∈ vertices E := by
  have step : ∀ x y, (x, y) ∈ E → x ∈ vertices E ∧ y ∈ vertices E := by
    intro x y he
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he),
      List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)⟩
  exact h.2.elim (step u v) (fun h' => (step v u h').symm)

private theorem valid_sound {ss : Cuts} (ok : Valid i.2.1 ss) :
    IsDistanceHereditary (Graph i) := by
  apply dist_of_crosses
  intro a b c hab hbc ne na p
  have ab := link_iff.mpr hab
  have bc := link_iff.mpr hbc
  obtain ⟨s, _, ha, hn, hs⟩ := ok a (both_mem ab).1 c (both_mem bc).2 b (both_mem ab).2
    ⟨ab, bc, fun e => ne (Fin.ext e), fun h => na (link_iff.mp h)⟩
  suffices ∀ x y : Fin i.1, ∀ q : (Graph i).Walk x y, x.val ∈ s → y.val ∉ s →
      ∃ z ∈ q.support, (Graph i).Adj a z ∧ (Graph i).Adj z c from this _ _ p ha hn
  intro x y q
  induction q with
  | nil => exact fun h h' => (h' h).elim
  | @cons u v w e q ih =>
    intro hu hw
    have l := link_iff.mpr e
    rcases hs u (both_mem l).1 v (both_mem l).2 ⟨hu, l⟩ with hv | ⟨hav, hvc⟩
    · obtain ⟨z, hz, h⟩ := ih hv hw
      exact ⟨z, by simp [hz], h⟩
    · exact ⟨v, by simp, link_iff.mp hav, link_iff.mp hvc⟩

-- Every edge endpoint is below the vertex count.
private abbrev InRange (i : PathwidthChordalGraphsInstance) : Prop :=
  ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1

private theorem in_range (hr : InRange i) (x : ℕ) (hx : x ∈ vertices i.2.1) : x < i.1 := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (hr e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (hr e he).2

-- Assume that every edge endpoint is below the vertex count and the graph is distance-hereditary.
-- Take the component of a in the graph avoiding all common neighbors of a and c.
-- The list built here has one such cut for each pair of listed endpoints, and each of its cuts is
-- a sublist of the endpoint list. This gives the bound on the encoded length of the list.
private theorem valid_complete (hr : InRange i) (hd : IsDistanceHereditary (Graph i)) :
    ∃ ss : Cuts, Valid i.2.1 ss ∧ (bitEncode ss).length ≤
      (bitEncode i).length ^ 2 * (2 * (bitEncode i).length ^ 2 + 1) := by
  classical
  let vs := vertices i.2.1
  let region (a c x : ℕ) : Prop := ∃ u v : Fin i.1, u.val = x ∧ v.val = a ∧
    ∃ p : (Graph i).Walk u v, ∀ z ∈ p.support, ¬(Link i.2.1 a z ∧ Link i.2.1 z c)
  let side (k : ℕ × ℕ) := vs.filter fun x => decide (region k.1 k.2 x)
  refine ⟨(vs.product vs).map side, ?_, ?_⟩
  · rintro a ha c hc b hb ⟨ab, bc, ne, na⟩
    let A : Fin i.1 := ⟨a, in_range hr a ha⟩
    let B : Fin i.1 := ⟨b, in_range hr b hb⟩
    let C : Fin i.1 := ⟨c, in_range hr c hc⟩
    refine ⟨side (a, c), List.mem_map_of_mem (List.mem_product.mpr ⟨ha, hc⟩), ?_⟩
    simp only [Boundary, side, List.mem_filter, decide_eq_true_eq]
    refine ⟨⟨ha, A, A, rfl, rfl, .nil, ?_⟩, ?_, ?_⟩
    · intro z hz h
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact h.1.1 (congrArg Fin.val hz.symm)
    · rintro ⟨_, u, v, hu, hv, p, hp⟩
      have eu : u = C := Fin.ext hu
      have ev : v = A := Fin.ext hv
      subst u v
      obtain ⟨z, hz, hz₁, hz₂⟩ := crosses_of_dist hd A B C (link_iff.mp ab)
        (link_iff.mp bc) (fun h => ne (congrArg Fin.val h)) (fun h => na (link_iff.mpr h))
        p.reverse
      exact hp z (by simpa using hz) ⟨link_iff.mpr hz₁, link_iff.mpr hz₂⟩
    · rintro x _ y hy ⟨⟨_, u, v, rfl, hv, p, hp⟩, hxy⟩
      by_cases h : Link i.2.1 a y ∧ Link i.2.1 y c
      · exact .inr h
      let Y : Fin i.1 := ⟨y, in_range hr y hy⟩
      have e : (Graph i).Adj u Y := link_iff.mp hxy
      refine .inl ⟨hy, Y, v, rfl, hv, .cons e.symm p, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hp z hz
  · have hE := length_le_length_bitEncode i.2.1
    have hi : (bitEncode i).length = 2 * i.1.size + 1 +
        (2 * (bitEncode i.2.1).length + 1 + (bitEncode i.2.2).length) := by
      rw [length_bitEncode_prod, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have hv : vs.length ≤ (bitEncode i).length := by
      simp only [vs, vertices, List.length_append, List.length_map]
      omega
    have hs : (bitEncode vs).length ≤ (bitEncode i).length ^ 2 :=
      (list_nat_encode_length_le vs i.1.size fun v h =>
        Nat.size_le_size (in_range hr v h).le).trans
          ((Nat.mul_le_mul hv (by omega)).trans_eq (pow_two _).symm)
    refine (length_bitEncode_list_le (List.forall_mem_map.mpr fun k _ =>
      (length_bitEncode_sublist List.filter_sublist).trans hs)).trans (Nat.mul_le_mul_right _ ?_)
    rw [List.length_map, pow_two]
    exact (List.length_product ..).trans_le (Nat.mul_le_mul hv hv)

end Certificates

-- Without this instance, the search for a decision procedure for `Valid` exceeds its size limit.
private instance instDecidableLink (E : Edges) (u v : ℕ) : Decidable (Link E u v) :=
  inferInstance

-- Turn the bounded quantifiers and implications into Boolean list tests.
private theorem polyCheck : PolyRaw fun z : PathwidthChordalGraphsInstance × Cuts =>
    decide (InRange z.1 ∧ Valid z.1.2.1 z.2) := by
  simp only [vertices, ↓List.decide_forall_mem, ↓List.decide_exists_mem, ↓decide_implies,
    dite_eq_ite, Bool.ite_true_right, ↓Bool.decide_and, ↓Bool.decide_or, ↓decide_not]
  fun_prop

/-- **PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pathwidthBipartiteDistanceHereditary_mem_NP :
    pathwidthBipartiteDistanceHereditaryDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have hd : (fun x => decide (∃ i : PathwidthChordalGraphsInstance, bitDecode x = some i ∧
      InRange i ∧ IsDistanceHereditary (Graph i))) ∈ Cslib.Complexity.NP :=
    mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
      (polyDecodable_prod dn (polyDecodable_prod de dn))
      (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
      (P := fun i => InRange i ∧ IsDistanceHereditary (Graph i)) (fun _ => decide_eq_true_iff)
      polyCheck (fun _ _ h => (of_decide_eq_true h).imp_right valid_sound)
      (Polynomial.X ^ 2 * (2 * Polynomial.X ^ 2 + 1)) fun i ⟨hr, hd⟩ => by
        obtain ⟨ss, hs, hl⟩ := valid_complete hr hd
        exact ⟨ss, decide_eq_true ⟨hr, hs⟩, by simpa using hl⟩
  convert Cslib.Complexity.and_mem_NP PathwidthBipartite.pathwidthBipartite_mem_NP hd using 2 with x
  unfold pathwidthBipartiteDistanceHereditaryDec PathwidthBipartite.pathwidthBipartiteDec
  cases bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨he, hb, hd, hk⟩, hf⟩ =>
        ⟨⟨⟨he, hb, hk⟩, hf⟩, fun e h => ⟨(he.2 e h).1, (he.2 e h).2.1⟩, hd⟩,
      fun ⟨⟨⟨he, hb, hk⟩, hf⟩, _, hd⟩ => ⟨⟨he, hb, hd, hk⟩, hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary
