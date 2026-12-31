/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# FEEDBACK ARC SET with total degree at most three belongs to NP

The number `n` of vertices is written in binary, so a certificate for an instance `(n, E, K)` need
not order all the vertices. It is a list `L` of vertices, ranked by their first positions in `L`;
a vertex that is not listed is ranked last. The check `check n E K L` asks that the instance is
well formed, counting degrees only at the endpoints of arcs, and that for all but at most `K` arcs
of `E` the head has a greater rank than the tail.

* `sound`: sorting the vertices by rank turns an accepted list into an ordering with at most `K`
  backward arcs. Sorting is only used in this proof.
* `complete`: for a well-formed instance and an ordering with at most `K` backward arcs, the
  endpoints of arcs, listed once each in that ordering, form an accepted list.
* `feedbackArcSetDegreeThree_mem_NP`: the problem belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree

open MetaMathlibExt BitstringEncoding
open FeedbackArcSet (FeedbackArcSetInstance FeedbackArcSetFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded values -/

-- The heads of the arcs of `E`, then their tails. A vertex occurs in this list as many times as
-- its total degree.
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.map Prod.snd ++ E.map Prod.fst

-- The arcs of `E` whose head does not have a greater rank than their tail.
private def bad (E : List (ℕ × ℕ)) (rank : ℕ → ℕ) : List (ℕ × ℕ) :=
  E.filter fun e => decide (rank e.2 ≤ rank e.1)

-- `(n, E, K)` is well formed, and at most `K` arcs of `E` are bad for the first positions in `L`.
private def check (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (L : List ℕ) : Bool :=
  decide (E.dedup = E) &&
  (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)) &&
  ((ends E).all fun v => decide (((ends E).filter fun w => decide (w = v)).length ≤ 3)) &&
  decide (0 < K) && decide (K ≤ E.length) && decide ((bad E L.idxOf).length ≤ K)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : FeedbackArcSetInstance × List ℕ =>
    check z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  unfold check bad ends
  fun_prop

private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} :
    check n E K L = true ↔ WellFormed (n, E, K) ∧ (bad E L.idxOf).length ≤ K := by
  have hdeg : (∀ v ∈ ends E, ((ends E).filter fun w => decide (w = v)).length ≤ 3) ↔
      ∀ v : ℕ, E.countP (fun e => e.2 = v) + E.countP (fun e => e.1 = v) ≤ 3 := by
    have hc (v : ℕ) : ((ends E).filter fun w => decide (w = v)).length =
        E.countP (fun e => e.2 = v) + E.countP (fun e => e.1 = v) := by
      rw [← List.countP_eq_length_filter, ends, List.countP_append, List.countP_map,
        List.countP_map]
      rfl
    refine ⟨fun h v => ?_, fun h v _ => (hc v).trans_le (h v)⟩
    by_cases hv : v ∈ ends E
    · exact hc v ▸ h v hv
    · rw [← hc, List.filter_eq_nil_iff.2 fun w hw => by simpa using ne_of_mem_of_not_mem hw hv]
      exact Nat.zero_le _
  simp only [check, WellFormed, FeedbackArcSet.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, hdeg,
    and_assoc, ne_eq]

/-! ### Soundness and completeness -/

-- An instance with an accepted list is well formed and feasible.
private theorem sound {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} (h : check n E K L = true) :
    WellFormed (n, E, K) ∧ FeedbackArcSetFeasible (n, E, K) := by
  obtain ⟨hw, hK⟩ := check_iff.1 h
  let cmp (a b : ℕ) := decide (L.idxOf a ≤ L.idxOf b)
  let ord := (List.range n).mergeSort cmp
  have hp : ord.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : ord.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
  have hm (v : ℕ) (hv : v < n) : ord.idxOf v < ord.length :=
    List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hv))
  refine ⟨hw, ord, hp, le_trans (List.Nodup.subperm (hw.1.1.filter _) fun e he => ?_).length_le hK⟩
  obtain ⟨he, hb⟩ := List.mem_filter.mp he
  obtain ⟨hu, hv, -⟩ := hw.1.2 e he
  have hle := List.pairwise_iff_getElem.mp hs _ _ (hm _ hv) (hm _ hu) (of_decide_eq_true hb)
  simp only [cmp, List.getElem_idxOf, decide_eq_true_eq] at hle
  exact List.mem_filter.mpr ⟨he, decide_eq_true hle⟩

-- A well-formed feasible instance has an accepted list without repeated entries, each of which is
-- an endpoint of an arc.
private theorem complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : FeedbackArcSetFeasible (n, E, K)) :
    ∃ L : List ℕ, check n E K L = true ∧ L.Nodup ∧ L ⊆ ends E := by
  obtain ⟨ord, hp, hb⟩ := hf
  have hnd : ord.Nodup := hp.nodup_iff.mpr List.nodup_range
  let L := ord.filter fun v => decide (v ∈ ends E)
  have hL : L.Pairwise fun a b => ord.idxOf a < ord.idxOf b := by
    refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
    rwa [hnd.idxOf_getElem, hnd.idxOf_getElem]
  refine ⟨L, check_iff.2 ⟨hw, le_trans (List.Nodup.subperm (hw.1.1.filter _) fun e he => ?_
    ).length_le hb⟩, hnd.filter _, fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2⟩
  obtain ⟨he, hb⟩ := List.mem_filter.mp he
  obtain ⟨hu, hv, hne⟩ := hw.1.2 e he
  have hmem {v : ℕ} (hv : v < n) (h : v ∈ ends E) : L.idxOf v < L.length :=
    List.idxOf_lt_length_of_mem (List.mem_filter.mpr
      ⟨hp.mem_iff.mpr (List.mem_range.mpr hv), decide_eq_true h⟩)
  have h₁ := hmem hu (List.mem_append_right _ (List.mem_map_of_mem he))
  have h₂ := hmem hv (List.mem_append_left _ (List.mem_map_of_mem he))
  have hlt : L.idxOf e.2 < L.idxOf e.1 := by
    refine lt_of_le_of_ne (of_decide_eq_true hb) fun h => hne ?_
    rw [← List.getElem_idxOf h₁, ← List.getElem_idxOf h₂]
    simp only [h]
  have := List.pairwise_iff_getElem.mp hL _ _ h₂ h₁ hlt
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact List.mem_filter.mpr ⟨he, decide_eq_true this⟩

/-! ### Membership in NP -/

/-- **FEEDBACK ARC SET with total degree at most 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackArcSetDegreeThree_mem_NP :
    feedbackArcSetDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ FeedbackArcSetFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => sound h) (Polynomial.X ^ 2) (fun ⟨n, E, K⟩ hi => ?_)
  · unfold feedbackArcSetDegreeThreeDec
    cases bitDecode (α := FeedbackArcSetInstance) x <;> simp
  · obtain ⟨L, hL, hnd, hs⟩ := complete hi.1 hi.2
    refine ⟨L, hL, (PolyRaw.length_encode_list_le L (bitEncode n).length fun v hv => ?_).trans ?_⟩
    · have : v < n := by
        rcases List.mem_append.mp (hs hv) with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exacts [(hi.1.1.2 e he).2.1, (hi.1.1.2 e he).1]
      exact PolyRaw.length_encode_nat_mono this.le
    · have h₁ := (hnd.subperm hs).length_le
      have h₂ := PolyRaw.length_le_encode_list E
      simp only [ends, List.length_append, List.length_map] at h₁
      simp only [Polynomial.eval_pow, Polynomial.eval_X, PolyRaw.length_encode_prod]
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree
