/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TOTAL DOMINATING SET belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of natural numbers, naming the chosen
vertices. The check `Accept` asks that the instance is well formed, that `D` has at most `K`
entries, that `n ≤ 2 |E|`, and that every `v < n` is joined by an edge to an entry of `D`. The
vertices in `D` then form a total dominating set (`accept_sound`).

The vertex count is binary, so the check never loops over the vertices of an arbitrary instance: it
runs over the numbers below `2 |E|`. This suffices, because in a feasible instance every vertex lies
on an edge, so that `n ≤ 2 |E|` (`vertex_bound`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding PolyRaw FrameLoop

-- The check of the list `D` of chosen vertices against a decoded instance.
private def Accept (i : TotalDominatingSetInstance) (D : List ℕ) : Prop :=
  WellFormed i ∧ D.length ≤ i.2.2 ∧ i.1 ≤ (i.2.1 ++ i.2.1).length ∧
    ∀ v ∈ List.range (i.2.1 ++ i.2.1).length, v < i.1 →
      ∃ u ∈ D, (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1

private instance instDecidableAccept (i : TotalDominatingSetInstance) (D : List ℕ) :
    Decidable (Accept i D) := by
  unfold Accept WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyAccept :
    PolyRaw fun z : TotalDominatingSetInstance × List ℕ => decide (Accept z.1 z.2) := by
  simp only [Accept, WellFormed, ← List.dedup_eq_self, ne_eq, imp_iff_not_or, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

-- The vertices in an accepted list form a total dominating set of at most `K` vertices.
private theorem accept_sound {i : TotalDominatingSetInstance} {D : List ℕ} (h : Accept i D) :
    TotalDominatingSetFeasible i := by
  obtain ⟨hw, hk, hn, hd⟩ := h
  let S := Finset.univ.filter fun u : Fin i.1 => u.val ∈ D
  have mem (u : Fin i.1) : u ∈ S ↔ u.val ∈ D := by simp [S]
  refine ⟨S, ?_, fun v => ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le D).trans hk)
    exact Finset.card_le_card_of_injOn Fin.val
      (fun u hu => List.mem_toFinset.mpr ((mem u).mp hu)) Fin.val_injective.injOn
  · obtain ⟨u, hu, h | h⟩ := hd v (List.mem_range.mpr (v.isLt.trans_le hn)) v.isLt
    · exact ⟨⟨u, (hw.2 _ h).1⟩, (mem _).mpr hu,
        fun e => (hw.2 _ h).2.2.1 (congrArg Fin.val e), Or.inl h⟩
    · exact ⟨⟨u, (hw.2 _ h).2.1⟩, (mem _).mpr hu,
        fun e => (hw.2 _ h).2.2.1 (congrArg Fin.val e.symm), Or.inr h⟩

-- Every vertex of a feasible instance is an endpoint of an edge.
private theorem vertex_bound {i : TotalDominatingSetInstance}
    (hf : TotalDominatingSetFeasible i) : i.1 ≤ (i.2.1 ++ i.2.1).length := by
  obtain ⟨S, _, hd⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : Finset.range i.1 ⊆ ends.toFinset := by
    intro v hv
    obtain ⟨u, _, _, h | h⟩ := hd ⟨v, Finset.mem_range.mp hv⟩
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem h))
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  simpa [ends] using (Finset.card_le_card hs).trans (List.toFinset_card_le ends)

-- For a well-formed instance with a total dominating set `S` of at most `K` vertices, the list of
-- the elements of `S` is accepted. It has at most `n ≤ 2 |E|` entries, each below `n`, so its
-- encoded length is at most twice the square of that of the instance.
private theorem accept_complete {i : TotalDominatingSetInstance} (hw : WellFormed i)
    (hf : TotalDominatingSetFeasible i) :
    ∃ D, Accept i D ∧ (bitEncode D).length ≤ 2 * (bitEncode i).length ^ 2 := by
  have hn := vertex_bound hf
  obtain ⟨S, hk, hd⟩ := hf
  have hl : (S.toList.map Fin.val).length = S.card := by simp
  refine ⟨S.toList.map Fin.val, ⟨hw, hl.trans_le hk, hn, fun v _ hv => ?_⟩, ?_⟩
  · obtain ⟨u, hu, huv⟩ := hd ⟨v, hv⟩
    exact ⟨u, List.mem_map_of_mem (Finset.mem_toList.mpr hu), huv.2⟩
  · have hs : S.card ≤ i.1 := by simpa using Finset.card_le_univ S
    have h₁ := length_encode_list_le (S.toList.map Fin.val) _ <| List.forall_mem_map.mpr
      fun u _ => length_encode_nat_mono u.isLt.le
    have h₂ := length_le_encode_list i.2.1
    have h₃ := length_encode_prod i
    have h₄ := length_encode_prod i.2
    rw [List.length_append] at hn
    rw [pow_two, ← mul_assoc]
    exact h₁.trans (Nat.mul_le_mul (by omega) (by omega))

/-- **TOTAL DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalDominatingSet_mem_NP :
    totalDominatingSetDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ TotalDominatingSetFeasible i) (fun x => ?_) polyAccept
    (fun i D h => ⟨(of_decide_eq_true h).1, accept_sound (of_decide_eq_true h)⟩)
    (2 * Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := TotalDominatingSetInstance) x <;>
      simp [totalDominatingSetDec, h]
  · simpa using accept_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
