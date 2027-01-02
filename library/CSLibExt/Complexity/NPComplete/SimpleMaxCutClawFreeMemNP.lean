/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SIMPLE MAX CUT on claw-free graphs is in NP

The binary vertex count may be exponentially large, but every vertex of a claw is an edge
endpoint. The verifier checks that the edge list is simple and in range, tests for claws on
its endpoints, and checks that the threshold $K$ is positive. It checks that the vertices
listed for one side of the cut are in range and that at least $K$ input edges cross the cut.

For a well-formed, feasible instance, filtering the endpoints to the chosen side preserves
the crossing edges witnessing feasibility. The resulting list encodes in at most as many
bits as the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp (edgeGraph)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-! ### The four-vertex test -/

private def endpoints (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

private theorem mem_endpoints {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ endpoints E ∧ e.2 ∈ endpoints E :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- The graph on all natural numbers, so a test can use labels without bound proofs. -/
private def labelGraph (E : List (ℕ × ℕ)) : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ E)

private def NoClaw (E : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  let G := labelGraph E
  ∀ c ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A,
    ¬ (a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)

private theorem wellFormed_iff (i : MaxCutInstance) :
    WellFormed i ↔ MaxCut.WellFormed i ∧ NoClaw i.2.1 (endpoints i.2.1) ∧ 0 < i.2.2 := by
  obtain ⟨n, E, K⟩ := i
  refine and_congr_right fun hw => and_congr (Iff.symm ?_) Iff.rfl
  have bound : ∀ v ∈ endpoints E, v < n := by
    intro v hv
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have link_iff {u v : Fin n} : (labelGraph E).Adj u.val v.val ↔ (edgeGraph n E).Adj u v := by
    simp [labelGraph, edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]
  constructor
  · rintro h ⟨c, a, b, d, -, -, -, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    have ends {u v : Fin n} (he : (edgeGraph n E).Adj u v) :
        u.val ∈ endpoints E ∧ v.val ∈ endpoints E := by
      rcases (link_iff.mpr he).2 with e | e
      · exact mem_endpoints e
      · exact (mem_endpoints e).symm
    exact h _ (ends ca).1 _ (ends ca).2 _ (ends cb).2 _ (ends cd).2
      ⟨mt Fin.ext hab, mt Fin.ext had, mt Fin.ext hbd, link_iff.mpr ca, link_iff.mpr cb,
       link_iff.mpr cd, mt link_iff.mp ab, mt link_iff.mp ad, mt link_iff.mp bd⟩
  · rintro h c hc a ha b hb d hd ⟨hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    refine h ⟨⟨c, bound c hc⟩, ⟨a, bound a ha⟩, ⟨b, bound b hb⟩, ⟨d, bound d hd⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, link_iff.mp ca, link_iff.mp cb, link_iff.mp cd,
      mt link_iff.mpr ab, mt link_iff.mpr ad, mt link_iff.mpr bd⟩
    all_goals simp only [ne_eq, Fin.mk.injEq]
    exacts [ca.1, cb.1, cd.1, hab, had, hbd]

/-! ### Checking one side of a cut -/

private def crosses (S : List ℕ) : ℕ × ℕ → Bool := fun e =>
  decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

private def Pass (i : MaxCutInstance) (S : List ℕ) : Prop :=
  WellFormed i ∧ (∀ v ∈ S, v < i.1) ∧ i.2.2 ≤ (i.2.1.filter (crosses S)).length

open Classical in
private theorem polyPass : PolyRaw (fun q : MaxCutInstance × List ℕ => decide (Pass q.1 q.2)) := by
  unfold Pass crosses
  simp only [wellFormed_iff, MaxCut.WellFormed, NoClaw, labelGraph, SimpleGraph.fromRel_adj,
    endpoints, ← List.dedup_eq_self, ← Nat.not_lt, ne_eq, List.decide_forall_mem,
    Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

private theorem sound {i : MaxCutInstance} {S : List ℕ} (h : Pass i S) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨hw, side, len⟩ := h
  refine ⟨hw, S.toFinset, fun v hv => side v (List.mem_toFinset.mp hv),
    i.2.1.filter (crosses S), List.filter_sublist, len, fun e he => ?_⟩
  simpa [crosses] using (List.mem_filter.mp he).2

private theorem complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ U : List ℕ, Pass i U ∧ (bitEncode U).length ≤ (bitEncode i).length := by
  obtain ⟨S, side, cut, sub, len, cross⟩ := hf
  let U := (endpoints i.2.1).filter (fun v => decide (v ∈ S))
  refine ⟨U, ⟨hw, fun v hv => side v (of_decide_eq_true (List.mem_filter.mp hv).2), ?_⟩, ?_⟩
  · have kept : cut.filter (crosses U) = cut := by
      refine List.filter_eq_self.mpr fun e he => ?_
      obtain ⟨hu, hv⟩ := mem_endpoints (sub.subset he)
      simpa [crosses, U, hu, hv] using cross e he
    exact len.trans (kept ▸ (sub.filter (crosses U)).length_le)
  · have size (E : List (ℕ × ℕ)) : (bitEncode (endpoints E)).length ≤ (bitEncode E).length := by
      unfold endpoints
      induction E with
      | nil => exact le_rfl
      | cons e es ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, length_bitEncode_cons,
          length_bitEncode_prod]
        omega
    refine (length_bitEncode_sublist List.filter_sublist).trans ((size i.2.1).trans ?_)
    rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
    omega

/-- **SIMPLE MAX CUT for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutClawFree_mem_NP :
    simpleMaxCutClawFreeDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaxCutFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyPass (fun _ _ h => sound (of_decide_eq_true h)) Polynomial.X (fun i h => ?_)
  · cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutClawFreeDec, hx]
  · simpa only [decide_eq_true_eq, Polynomial.eval_X] using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
