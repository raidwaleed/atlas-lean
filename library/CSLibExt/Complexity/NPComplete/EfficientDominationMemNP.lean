/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EfficientDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EFFICIENT DOMINATION (PERFECT CODE) belongs to NP

A certificate for an instance `(n, E)` is a list `C` of natural numbers. The check `Check` asks that
`(n, E)` is well formed and that every endpoint `v` of an edge has exactly one dominator in `C`:
some entry of `C` is `v` or is joined to `v` by an edge, and all such entries are equal.

The dominating set is the set of the vertices in `C` together with the vertices on no edge, which
dominate only themselves. So the certificate need not list the isolated vertices, of which there
may be exponentially many, since the vertex count is written in binary.

* `sound`: an instance with a passing list is well formed and has an efficient dominating set.
* `complete`: on a well-formed instance with an efficient dominating set, the endpoints of edges
  that belong to the set form a passing list. The length of its encoding is at most the square of
  that of the encoding of the instance.
* `efficientDomination_mem_NP`: EFFICIENT DOMINATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check -/

/-- The endpoints of the edges in `E`, with repetitions. -/
private def endpoints (E : List (ℕ × ℕ)) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

/-- The vertex `u` is `v` or is joined to `v` by an edge of `E`. -/
private def Dominates (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := u = v ∨ (u, v) ∈ E ∨ (v, u) ∈ E

/-- The instance `i` is well formed, and every endpoint of an edge has exactly one dominator in
the list `C`. -/
private def Check (i : EfficientDominationInstance) (C : List ℕ) : Prop :=
  WellFormed i ∧ ∀ v ∈ endpoints i.2,
    ∃ u ∈ C, Dominates i.2 u v ∧ ∀ w ∈ C, ¬ Dominates i.2 w v ∨ w = u

private instance instDecidableCheck (i : EfficientDominationInstance) (C : List ℕ) :
    Decidable (Check i C) := by
  unfold Check WellFormed Dominates
  infer_instance

private theorem dominates_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    Dominates E u v ↔ u = v ∨ (Graph (n, E)).Adj u v := by
  simp only [Dominates, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    Fin.ext_iff]
  tauto

/-- If `u` dominates `v`, then `u` and `v` are equal or both are endpoints of edges. -/
private theorem Dominates.eq_or_mem {E : List (ℕ × ℕ)} {u v : ℕ} (h : Dominates E u v) :
    u = v ∨ u ∈ endpoints E ∧ v ∈ endpoints E := by
  simp only [endpoints, List.mem_append, List.mem_map, Prod.exists]
  rcases h with h | h | h
  · exact .inl h
  · exact .inr ⟨.inl ⟨_, _, h, rfl⟩, .inr ⟨_, _, h, rfl⟩⟩
  · exact .inr ⟨.inr ⟨_, _, h, rfl⟩, .inl ⟨_, _, h, rfl⟩⟩

private theorem lt_of_mem_endpoints {i : EfficientDominationInstance} (hw : WellFormed i) {v : ℕ}
    (hv : v ∈ endpoints i.2) : v < i.1 := by
  simp only [endpoints, List.mem_append, List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hv
  · exact (hw.2 e he).1
  · exact (hw.2 e he).2.1

/-- **Soundness.** If a list passes the check, then the instance is well formed and has an
efficient dominating set: the vertices in the list, together with the vertices on no edge. -/
private theorem sound {i : EfficientDominationInstance} {C : List ℕ} (h : Check i C) :
    WellFormed i ∧ EfficientDominationFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hw, hc⟩ := h
  refine ⟨hw, Finset.univ.filter fun v => v.val ∈ C ∨ v.val ∉ endpoints E, fun v => ?_⟩
  simp only [← dominates_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v.val ∈ endpoints E
  · obtain ⟨u, hu, hd, hq⟩ := hc v hv
    have mem {w : ℕ} (h : Dominates E w v) : w ∈ endpoints E :=
      h.eq_or_mem.elim (· ▸ hv) And.left
    refine ⟨⟨u, lt_of_mem_endpoints hw (mem hd)⟩, ⟨.inl hu, hd⟩, fun w ⟨hw, hwd⟩ => Fin.ext ?_⟩
    exact (hq w (hw.resolve_right (not_not.mpr (mem hwd)))).resolve_left (not_not.mpr hwd)
  · refine ⟨v, ⟨.inr hv, .inl rfl⟩, fun w hw => Fin.ext ?_⟩
    exact hw.2.eq_or_mem.resolve_right fun h => hv h.2

/-- **Completeness.** A well-formed instance with an efficient dominating set has a passing list,
the endpoints of edges that belong to the set, whose encoding has length at most the square of the
length of the encoding of the instance. -/
private theorem complete {i : EfficientDominationInstance} (hw : WellFormed i)
    (hf : EfficientDominationFeasible i) :
    ∃ C, Check i C ∧ (bitEncode C).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨S, hS⟩ := hf
  simp only [← dominates_iff] at hS
  refine ⟨(endpoints E).filter fun v => ∃ h : v < n, ⟨v, h⟩ ∈ S, ⟨hw, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨u, ⟨hu, hd⟩, hq⟩ := hS ⟨v, lt_of_mem_endpoints hw hv⟩
    refine ⟨u, ?_, hd, fun w hw => or_iff_not_imp_left.mpr fun h => ?_⟩
    · simpa [hu] using hd.eq_or_mem.elim (· ▸ hv) And.left
    · obtain ⟨hwn, hwS⟩ := of_decide_eq_true (List.mem_filter.mp hw).2
      exact congrArg Fin.val (hq ⟨w, hwn⟩ ⟨hwS, not_not.mp h⟩)
  · refine (PolyRaw.length_encode_list_le _ n.size fun v hv => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size (lt_of_mem_endpoints hw (List.mem_filter.mp hv).1).le
    · have hl : (endpoints E).length = 2 * E.length := by simp [endpoints, two_mul]
      have hE := PolyRaw.length_le_encode_list E
      refine (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hl.le)).trans ?_
      rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      nlinarith [Nat.mul_le_mul_right (2 * n.size + 1) hE]

/-! ### Membership in NP -/

private theorem polyCheck : PolyRaw fun q : EfficientDominationInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, endpoints, WellFormed, Dominates, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_exists_mem, List.decide_forall_mem]
  fun_prop

/-- **EFFICIENT DOMINATION (PERFECT CODE) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem efficientDomination_mem_NP :
    efficientDominationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := EfficientDominationInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ EfficientDominationFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := EfficientDominationInstance) x <;> simp [efficientDominationDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
