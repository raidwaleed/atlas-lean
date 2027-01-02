/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.NPClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP

This module proves `maximumLeafSpanningTreeFourRegular_mem_NP`: MAXIMUM LEAF SPANNING TREE
restricted to graphs that are regular of degree 4, with `0 < K ≤ |V|`, belongs to NP.

The proof intersects MAXIMUM LEAF SPANNING TREE, which belongs to NP by
`MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP`, with a polynomial-time test of the extra
conditions, and uses that NP is closed under intersection with P (`inf_mem_NP_of_mem_P`);
`BoundedOccurrenceThreeSat.boundedOccurrenceThreeSat_mem_NP` adds its occurrence test in the same
way. The number `n` of vertices is written in binary, so the test never runs over the vertices; it
reads the edge list. On a well-formed instance of MAXIMUM LEAF SPANNING TREE, the degree of a vertex
`v` is the number of times `v` occurs as an endpoint of an edge, so the graph is regular of degree 4
exactly when every endpoint occurs at most 4 times and there are `2 n` edges: the `n` degrees, each
at most 4, then sum to twice the number of edges, `4 n` (`regular_iff`). On the decoded instance,
the test `check` asks that no endpoint occurs five times, that there are `2 n` edges and that
`0 < K ≤ n`; `sideCheck` runs it on the instance that a bit string decodes to and rejects the other
bit strings. `dec_eq` shows that the restricted problem is MAXIMUM LEAF SPANNING TREE together with
this test.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (MaximumLeafSpanningTreeInstance maximumLeafSpanningTreeDec)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Degrees in the graph of an edge list -/

/-- The endpoints of the edges of an edge list: the first endpoints, then the second ones. -/
private def endpoints (es : List (ℕ × ℕ)) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

-- Without loops, `v` occurs among the endpoints once for each edge at `v`.
private theorem count_endpoints {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ e.2) (v : ℕ) :
    (endpoints es).count v = es.countP fun e => e.1 = v ∨ e.2 = v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have h := ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
    simp only [endpoints, List.map_cons, List.cons_append, List.count_append, List.count_cons,
      List.countP_cons, beq_iff_eq] at h ⊢
    by_cases h1 : e.1 = v
    · have h2 : ¬e.2 = v := fun h2 => he (h1.trans h2.symm)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (decide_eq_true (Or.inl h1))]
      omega
    · by_cases h2 : e.2 = v
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (decide_eq_true (Or.inr h2))]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp [h1, h2])]
        omega

/-- On a well-formed instance, the degree of a vertex is its number of occurrences as an
endpoint. -/
private theorem degree_eq {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) (v : Fin n)
    [Fintype ((edgeGraph n es).neighborSet v)] :
    (edgeGraph n es).degree v = (endpoints es).count (v : ℕ) := by
  classical
  obtain ⟨-, hnd, hes⟩ := hw
  -- The edges at `v`, and the other endpoint of an edge at `v`.
  set inc := es.filter fun e => e.1 = (v : ℕ) ∨ e.2 = (v : ℕ) with hinc
  let other : ℕ × ℕ → ℕ := fun e => if e.1 = (v : ℕ) then e.2 else e.1
  have hadj : ∀ w : Fin n, (edgeGraph n es).Adj v w ↔
      (v : ℕ) ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es) := by
    intro w
    simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  have hmem : ∀ w : ℕ, w ∈ inc.map other ↔
      ∃ hw : w < n, (edgeGraph n es).Adj v ⟨w, hw⟩ := by
    intro w
    simp only [hadj, List.mem_map, hinc, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hv⟩, rfl⟩
      obtain ⟨h1, h2, hne, -⟩ := hes e he
      by_cases h : e.1 = (v : ℕ)
      · have ho : other e = e.2 := ite_eq_left h
        rw [ho]
        refine ⟨h2, fun h' => hne (h.trans h'), Or.inl ?_⟩
        rw [← h]
        exact he
      · have hv2 : e.2 = (v : ℕ) := hv.resolve_left h
        have ho : other e = e.1 := ite_eq_right h
        rw [ho]
        refine ⟨h1, fun h' => h h'.symm, Or.inr ?_⟩
        rw [← hv2]
        exact he
    · rintro ⟨hwn, hne, hvw | hwv⟩
      · exact ⟨((v : ℕ), w), ⟨hvw, Or.inl rfl⟩, ite_eq_left rfl⟩
      · exact ⟨(w, (v : ℕ)), ⟨hwv, Or.inr rfl⟩, ite_eq_right fun h => hne h.symm⟩
  have hnodup : (inc.map other).Nodup := by
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro x hx y hy hxy
    simp only [hinc, List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨-, -, hx12, hxr⟩ := hes x hx.1
    obtain ⟨-, -, hy12, hyr⟩ := hes y hy.1
    simp only [other] at hxy
    by_cases h1 : x.1 = (v : ℕ) <;> by_cases h2 : y.1 = (v : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] at hxy
    · exact Prod.ext (h1.trans h2.symm) hxy
    · have hy2 : y.2 = (v : ℕ) := hy.2.resolve_left h2
      exact absurd (show (x.2, x.1) ∈ es by rw [hxy, h1, ← hy2]; exact hy.1) hxr
    · have hx2 : x.2 = (v : ℕ) := hx.2.resolve_left h1
      exact absurd (show (y.2, y.1) ∈ es by rw [← hxy, h2, ← hx2]; exact hx.1) hyr
    · exact Prod.ext hxy ((hx.2.resolve_left h1).trans (hy.2.resolve_left h2).symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    count_endpoints (fun e he => (hes e he).2.2.1), List.countP_eq_length_filter, ← hinc,
    ← List.length_map (f := other), ← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun w _ => (w : ℕ)) (fun w hw => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_)
  · rw [List.mem_toFinset, hmem]
    exact ⟨w.isLt, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩
  · obtain ⟨hbn, hadj⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
    exact ⟨⟨b, hbn⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩

/-- **Regularity from the endpoint counts.** On a well-formed instance, the graph is regular of
degree 4 exactly when every endpoint occurs at most four times and there are `2 n` edges. -/
private theorem regular_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) {hlf : (edgeGraph n es).LocallyFinite} :
    (edgeGraph n es).IsRegularOfDegree 4 ↔
      (∀ a ∈ endpoints es, (endpoints es).count a ≤ 4) ∧ es.length = 2 * n := by
  classical
  have hall : ∀ a ∈ endpoints es, a < n := by
    intro a ha
    simp only [endpoints, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hw.2.2 e he).1
    · exact (hw.2.2 e he).2.1
  -- The endpoint counts of the vertices sum to twice the number of edges.
  have hsum : ∑ v : Fin n, (endpoints es).count (v : ℕ) = 2 * es.length := by
    rw [Fin.sum_univ_eq_sum_range (fun a => (endpoints es).count a) n]
    have hlen : (endpoints es).length = 2 * es.length := by
      simp only [endpoints, List.length_append, List.length_map]
      omega
    rw [← hlen, ← List.sum_toFinset_count_eq_length]
    refine (Finset.sum_subset (fun a ha => Finset.mem_range.mpr (hall a (List.mem_toFinset.mp ha)))
      (fun a _ ha => List.count_eq_zero_of_not_mem (by simpa using ha))).symm
  have hfour : ∑ _v : Fin n, 4 = 4 * n := by simp [mul_comm]
  constructor
  · intro hreg
    refine ⟨fun a ha => ?_, ?_⟩
    · have h := hreg ⟨a, hall a ha⟩
      rw [degree_eq hw] at h
      exact h.le
    · have h : ∑ v : Fin n, (endpoints es).count (v : ℕ) = ∑ _v : Fin n, 4 :=
        Finset.sum_congr rfl fun v _ => by rw [← degree_eq hw v, hreg v]
      omega
  · rintro ⟨hle, hE⟩ v
    have hle' : ∀ u : Fin n, (endpoints es).count (u : ℕ) ≤ 4 := by
      intro u
      by_cases hu : (u : ℕ) ∈ endpoints es
      · exact hle _ hu
      · rw [List.count_eq_zero_of_not_mem hu]
        omega
    have heq : ∑ u : Fin n, (endpoints es).count (u : ℕ) = ∑ _u : Fin n, 4 := by omega
    rw [degree_eq hw]
    exact (Finset.sum_eq_sum_iff_of_le fun u _ => hle' u).mp heq v (Finset.mem_univ v)

/-! ### The test of the restriction -/

/-- The test of the restriction on a decoded instance `(n, E, K)`: every endpoint of `E` occurs at
most four times, `E` has `2 n` entries, and `0 < K ≤ n`. -/
private def check (i : MaximumLeafSpanningTreeInstance) : Bool :=
  (endpoints i.2.1).all (fun a => decide ((endpoints i.2.1).count a < 5)) &&
    decide (i.2.1.length = 2 * i.1) && decide (0 < i.2.2) && decide (i.2.2 < i.1 + 1)

private theorem polyCheck : PolyRaw check := by
  unfold check endpoints
  simp only [List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-- The test `check` on the instance that a bit string decodes to; undecodable bit strings are
rejected. -/
private def sideCheck (x : List Bool) : Bool := (bitDecode x).elim false check

private theorem isPolyTime_sideCheck : IsPolyTime sideCheck :=
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list cp)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dp)
      polyDecodable_nat)) polyCheck false

/-! ### Membership in NP -/

/-- The restricted problem is MAXIMUM LEAF SPANNING TREE together with the test. -/
private theorem dec_eq (x : List Bool) :
    maximumLeafSpanningTreeFourRegularDec x = (maximumLeafSpanningTreeDec x && sideCheck x) := by
  classical
  unfold maximumLeafSpanningTreeFourRegularDec maximumLeafSpanningTreeDec sideCheck
  cases bitDecode (α := MaximumLeafSpanningTreeInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    rw [Bool.eq_iff_iff]
    simp only [Option.elim_some, check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hw, hr, hK⟩, hf⟩
      exact ⟨⟨hw, hf⟩, ⟨(regular_iff hw).1 hr, hK.1⟩, hK.2⟩
    · rintro ⟨⟨hw, hf⟩, ⟨hr, h0⟩, hn⟩
      exact ⟨⟨hw, (regular_iff hw).2 hr, h0, hn⟩, hf⟩

/-- **MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLeafSpanningTreeFourRegular_mem_NP :
    maximumLeafSpanningTreeFourRegularDec ∈ Cslib.Complexity.NP := by
  rw [show maximumLeafSpanningTreeFourRegularDec = maximumLeafSpanningTreeDec ⊓ sideCheck from
    funext dec_eq]
  exact ComplexityTheory.inf_mem_NP_of_mem_P
    MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP isPolyTime_sideCheck

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
