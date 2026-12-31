/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Induced matching on bipartite graphs belongs to NP

A certificate pairs a list of the endpoints of edges that lie in one color class with a list of the
selected edges. The verifier checks that the instance `(n, E, K)` is well formed, that every edge of
`E` has exactly one endpoint in the first list, and that `K` is positive. It keeps the entries of
`E` that occur in the second list, which gives a sublist of `E`, and checks that this sublist has at
least `K` entries and is an induced matching. The first list needs no entries for isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite

open MetaMathlibExt BitstringEncoding
open MaximumInducedMatching (MaximumInducedMatchingInstance MaximumInducedMatchingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Certificate := List ℕ × List (ℕ × ℕ)

-- What `MaximumInducedMatchingFeasible` asks of a sublist `M` of `E`, for an instance `(n, E, K)`.
private def Induced (i : MaximumInducedMatchingInstance) (M : List (ℕ × ℕ)) : Prop :=
  i.2.2 ≤ M.length ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ e ∈ i.2.1, ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      ¬ ((e.1 = p.1 ∨ e.1 = p.2) ∧ (e.2 = q.1 ∨ e.2 = q.2) ∨
        (e.2 = p.1 ∨ e.2 = p.2) ∧ (e.1 = q.1 ∨ e.1 = q.2))

private def Check (i : MaximumInducedMatchingInstance) (c : Certificate) : Prop :=
  MaximumInducedMatching.WellFormed i ∧ (∀ e ∈ i.2.1, e.1 ∈ c.1 ↔ e.2 ∉ c.1) ∧ 0 < i.2.2 ∧
    Induced i (i.2.1.filter fun e => e ∈ c.2)

private instance instDecidableCheck (i : MaximumInducedMatchingInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check MaximumInducedMatching.WellFormed Induced
  infer_instance

private theorem sound {i : MaximumInducedMatchingInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ MaximumInducedMatchingFeasible i := by
  obtain ⟨hw, hC, hK, hM⟩ := h
  have col : (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Coloring Bool :=
    .mk (fun v => decide (v.val ∈ c.1)) fun h he => h.2.elim
      (fun h => iff_not_self ((decide_eq_decide.mp he).symm.trans (hC _ h)))
      fun h => iff_not_self ((decide_eq_decide.mp he).trans (hC _ h))
  exact ⟨⟨hw, col.colorable, hK⟩, _, List.filter_sublist, hM⟩

private theorem complete {i : MaximumInducedMatchingInstance} (hw : WellFormed i)
    (hf : MaximumInducedMatchingFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, ⟨col⟩, hK⟩ := hw
  obtain ⟨M, hM, hi⟩ := hf
  let C := (E.map Prod.fst ++ E.map Prod.snd).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 0
  have hC {v : ℕ} (h : v < n) (hv : v ∈ E.map Prod.fst ++ E.map Prod.snd) :
      v ∈ C ↔ col ⟨v, h⟩ = 0 :=
    List.mem_filter.trans ((and_iff_right hv).trans (decide_eq_true_iff.trans
      (exists_prop_of_true h)))
  have hME : (E.filter fun e => e ∈ M) = M := by
    have h := hM.filter fun e => e ∈ M
    rw [List.filter_eq_self.mpr (by simp)] at h
    exact (h.eq_of_length_le ((hw.1.filter _).length_le_of_subset fun e he => by
      simpa using (List.mem_filter.mp he).2)).symm
  refine ⟨(C, M), ⟨hw, fun e he => ?_, hK, hME.symm ▸ hi⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    have hne := col.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩) ⟨by simpa using h₃, .inl he⟩
    rw [hC h₁ (List.mem_append_left _ (List.mem_map_of_mem he)),
      hC h₂ (List.mem_append_right _ (List.mem_map_of_mem he))]
    omega
  · have hCl : C.length ≤ 2 * (bitEncode E).length := (List.length_filter_le _ _).trans (by
      have := length_le_length_bitEncode E
      simp only [List.length_append, List.length_map]
      omega)
    have hl := (length_bitEncode_list_le (l := C) (m := n.size) fun v hv => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size (of_decide_eq_true (List.mem_filter.mp hv).2).fst.le).trans
        (Nat.mul_le_mul_right _ hCl)
    have hMl : (bitEncode M).length ≤ (bitEncode E).length := length_bitEncode_sublist hM
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith [Nat.zero_le (K.size * (n.size + (bitEncode E).length + 1))]

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : MaximumInducedMatchingInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, MaximumInducedMatching.WellFormed, Induced, ← List.dedup_eq_self, ne_eq,
    ← or_iff_not_imp_left, Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist,
    beq_eq_decide, List.decide_forall_mem]
  fun_prop

/-- **INDUCED MATCHING belongs to NP on bipartite graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumInducedMatchingBipartite_mem_NP :
    maximumInducedMatchingBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := MaximumInducedMatchingInstance) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list cn) ce)
    (polyDecodable_prod (polyDecodable_list dn) de)
    (P := fun i => WellFormed i ∧ MaximumInducedMatchingFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := MaximumInducedMatchingInstance) x <;>
      simp [maximumInducedMatchingBipartiteDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite
