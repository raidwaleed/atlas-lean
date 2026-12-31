/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SIMPLE MAX CUT on cubic graphs belongs to NP

The certificate for an instance `(n, E, K)` lists the vertices on one side of a cut. On decoded
values, the verifier checks that `(n, E, K)` is a well-formed MAXIMUM CUT instance with `0 < K`,
that every vertex has exactly three neighbors, that the certificate lists only vertices, and that
at least `K` edges have exactly one end in the certificate.

Every vertex of a cubic graph occurs among the edge endpoints, so `n` is at most twice the number
of edges. The verifier tests this inequality and loops over the numbers below twice the number of
edges, never up to an unchecked binary number. The shared theorem
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles the encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Checking the graph and the cut -/

-- The numbers `w < m` for which `es` contains `(v, w)` or `(w, v)`.
private def neighbors (es : List (ℕ × ℕ)) (m v : ℕ) : List ℕ :=
  (List.range m).filter fun w => decide ((v, w) ∈ es) || decide ((w, v) ∈ es)

-- The first conjunct is `MaxCut.WellFormed i`. The loop bound `m` is twice the number of edges,
-- written as the length of a list because `PolyRaw.range_length_comp` needs one.
private def check (i : MaxCutInstance) (S : List ℕ) : Bool :=
  let (n, es, K) := i
  let m := (es ++ es).length
  decide (es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) &&
    decide (0 < K) && decide (n ≤ m) &&
    (List.range m).all (fun v => decide (n ≤ v) || decide ((neighbors es m v).length = 3)) &&
    S.all (fun v => decide (v < n)) &&
    decide (K ≤ (es.filter fun e => !decide (decide (e.1 ∈ S) = decide (e.2 ∈ S))).length)

-- If `n ≤ m`, the degree of a vertex of a well-formed MAXIMUM CUT instance is the length of the
-- list of its neighbors below `m`.
open Classical in
private theorem degree_eq {n m K : ℕ} {es : List (ℕ × ℕ)} (hw : MaxCut.WellFormed (n, es, K))
    (hn : n ≤ m) (v : Fin n) : (edgeGraph n es).degree v = (neighbors es m v).length := by
  rw [neighbors, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, List.mem_toFinset, List.mem_filter,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨w, ⟨-, h⟩, rfl⟩
    exact ⟨w.isLt.trans_le hn, h⟩
  · rintro ⟨-, h⟩
    have hb : w < n ∧ v.val ≠ w := h.elim (fun h => ⟨(hw.2 _ h).2.1, (hw.2 _ h).2.2.1⟩)
      fun h => ⟨(hw.2 _ h).1, (hw.2 _ h).2.2.1.symm⟩
    exact ⟨⟨w, hb.1⟩, ⟨fun e => hb.2 (congrArg Fin.val e), h⟩, rfl⟩

private theorem check_sound {i : MaxCutInstance} {S : List ℕ} (h : check i S = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨n, es, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hw, hK⟩, hn⟩, hd⟩, hS⟩, hc⟩ := h
  refine ⟨⟨hw, fun v => ?_, hK⟩, S.toFinset, by simpa using hS, _, List.filter_sublist, hc, ?_⟩
  · rw [degree_eq (K := K) hw hn]
    exact (hd v (v.isLt.trans_le hn)).resolve_left v.isLt.not_ge
  · intro e he
    have := (List.mem_filter.mp he).2
    by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp_all

-- Every vertex must occur, even though the instance specifies the number of vertices in binary.
private theorem vertices_le {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K)) :
    n ≤ 2 * es.length := by
  classical
  have h : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro v hv
    let u : Fin n := ⟨v, List.mem_range.mp hv⟩
    have hd : 0 < (edgeGraph n es).degree u := by rw [hw.2.1 u]; decide
    obtain ⟨w, hw'⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp hd
    rw [List.mem_append]
    rcases hw'.2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa [two_mul] using (List.nodup_range.subperm h).length_le

-- A well-formed and feasible instance with a canonical encoding of length `x` has an accepted
-- certificate of encoded length at most `2 * x * (4 * x + 1)`.
private theorem check_complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ S, check i S = true ∧
      (bitEncode S).length ≤ 2 * (bitEncode i).length * (2 * (2 * (bitEncode i).length) + 1) := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨S, hS, L, hL, hK, hc⟩ := hf
  have hn := vertices_le hw
  have hm : n ≤ (es ++ es).length := by simpa [two_mul] using hn
  refine ⟨S.toList, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      Finset.mem_toList]
    refine ⟨⟨⟨⟨⟨hw.1, hw.2.2⟩, hm⟩, fun v _ => ?_⟩, hS⟩, hK.trans ?_⟩
    · refine (le_or_gt n v).imp_right fun hv => ?_
      exact (degree_eq hw.1 hm ⟨v, hv⟩).symm.trans (hw.2.1 _)
    · refine (congrArg List.length (List.filter_eq_self.mpr fun e he => ?_)).symm.trans_le
        (hL.filter _).length_le
      rcases hc e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  · have hl := hn.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le
      (bitDecode_bitEncode ((n, es, K) : MaxCutInstance))))
    refine bounded_nat_list_encode_length_le _ _ ?_ fun v hv =>
      (hS v (Finset.mem_toList.mp hv)).trans_le hl
    rw [Finset.length_toList]
    refine le_trans ?_ hl
    simpa using Finset.card_le_card (t := Finset.range n) fun v hv => Finset.mem_range.mpr (hS v hv)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun z : MaxCutInstance × List ℕ => check z.1 z.2 := by
  simp only [check, neighbors, ← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **SIMPLE MAX CUT on cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleMaxCutCubic_mem_NP :
    simpleMaxCutCubicDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MaxCutInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ MaxCutFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (2 * Polynomial.X * (2 * (2 * Polynomial.X) + 1)) fun i h => ?_
  · cases h : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutCubicDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic
