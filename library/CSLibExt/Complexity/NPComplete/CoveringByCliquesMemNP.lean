/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCliquesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# COVERING BY CLIQUES belongs to NP

For a well-formed, feasible instance whose canonical encoding has length `m`, the verifier
accepts a certificate of encoded length at most `12 * (m + 1) ^ 3`. This witness lists the
cliques, each as a list of vertex labels.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The list conditions ignore repetitions and allow unused labels outside the vertex set. -/
private def Covers (es : List (ℕ × ℕ)) (cs : List (List ℕ)) : Prop :=
  (∀ s ∈ cs, ∀ u ∈ s, ∀ v ∈ s, u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es) ∧
    ∀ e ∈ es, ∃ s ∈ cs, e.1 ∈ s ∧ e.2 ∈ s

-- Intersecting the lists with the vertex set recovers a cover from any passing certificate.
private theorem feasible_of_covers {i : CoveringByCliquesInstance} {cs : List (List ℕ)}
    (hk : cs.length ≤ i.2.2) (hc : Covers i.2.1 cs) : CoveringByCliquesFeasible i := by
  refine ⟨cs.length, hk, fun j => {v | v.val ∈ cs.get j}, fun j => ?_, ?_⟩
  · intro u hu v hv hne
    exact ⟨hne, (hc.1 _ (cs.get_mem j) u.val hu v.val hv).resolve_left (hne ∘ Fin.ext)⟩
  · intro u v huv
    rcases huv.2 with he | he
    · obtain ⟨s, hs, hu, hv⟩ := hc.2 _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨j, hu, hv⟩
    · obtain ⟨s, hs, hv, hu⟩ := hc.2 _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨j, hu, hv⟩

-- Restrict the cliques to occurrences in the endpoint list, without enumerating `Fin n`.
private theorem sparse_cover {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : CoveringByCliquesFeasible (n, es, K)) :
    ∃ cs : List (List ℕ), cs.length ≤ K ∧ Covers es cs ∧
      ∀ s ∈ cs, s.length ≤ 2 * es.length ∧ ∀ v ∈ s, v < n := by
  classical
  obtain ⟨k, hk, S, hcl, hcov⟩ := hf
  let ends := es.flatMap fun e => [e.1, e.2]
  let row := fun j => ends.filter fun v => decide (∃ a ∈ S j, a.val = v)
  have mem (j : Fin k) (v : ℕ) : v ∈ row j ↔ v ∈ ends ∧ ∃ a ∈ S j, a.val = v := by
    simp only [row, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.ofFn row, by simpa using hk, ⟨?_, ?_⟩, ?_⟩
  · intro s hs u hu v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨a, ha, rfl⟩ := ((mem j u).mp hu).2
    obtain ⟨b, hb, rfl⟩ := ((mem j v).mp hv).2
    by_cases hab : a = b
    · exact Or.inl (congrArg Fin.val hab)
    · exact Or.inr (hcl j ha hb hab).2
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    obtain ⟨j, ha, hb⟩ := hcov ⟨e.1, hu⟩ ⟨e.2, hv⟩
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    exact ⟨row j, List.mem_ofFn.mpr ⟨j, rfl⟩,
      (mem j _).mpr ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, _, ha, rfl⟩,
      (mem j _).mpr ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, _, hb, rfl⟩⟩
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨(List.length_filter_le _ ends).trans ?_, fun v hv => ?_⟩
    · simp [ends, List.length_flatMap, Nat.mul_comm]
    · obtain ⟨a, -, rfl⟩ := ((mem j v).mp hv).2
      exact a.isLt

private theorem short_cover {n K : ℕ} {es : List (ℕ × ℕ)} {cs : List (List ℕ)}
    (hc : cs.length ≤ es.length)
    (hs : ∀ s ∈ cs, s.length ≤ 2 * es.length ∧ ∀ v ∈ s, v < n) :
    (bitEncode cs).length ≤ 12 * ((bitEncode (n, es, K)).length + 1) ^ 3 := by
  let m := (bitEncode (n, es, K)).length
  have he : es.length ≤ m := decoded_middle_list_length_le (bitDecode_bitEncode (n, es, K))
  have hn : n.size ≤ m := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact PolyRaw.length_encode_fst_le (n, es, K)
  have hrow : ∀ s ∈ cs, (bitEncode s).length ≤ 2 * m * (2 * m + 1) := by
    intro s h
    obtain ⟨hl, hv⟩ := hs s h
    exact (list_nat_encode_length_le s m fun v h' =>
      (Nat.size_le_size (hv v h').le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  refine (PolyRaw.length_encode_list_le cs _ hrow).trans
    ((Nat.mul_le_mul_right _ (hc.trans he)).trans ?_)
  nlinarith [Nat.zero_le (m ^ 3)]

private instance instDecidableWellFormed (i : CoveringByCliquesInstance) :
    Decidable (WellFormed i) := by unfold WellFormed; infer_instance

private instance instDecidableCovers (es : List (ℕ × ℕ)) (cs : List (List ℕ)) :
    Decidable (Covers es cs) := by unfold Covers; infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheckCover : PolyRaw fun z : CoveringByCliquesInstance × List (List ℕ) =>
    decide (WellFormed z.1 ∧ z.2.length ≤ z.1.2.2 ∧ Covers z.1.2.1 z.2) := by
  simp only [WellFormed, Covers, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  fun_prop

/-- **COVERING BY CLIQUES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem coveringByCliques_mem_NP :
    coveringByCliquesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := CoveringByCliquesInstance) (β := List (List ℕ))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ CoveringByCliquesFeasible i) (fun x => ?_) polyCheckCover
    (fun i cs h => ?_) (Polynomial.C 12 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := CoveringByCliquesInstance) x <;> simp [coveringByCliquesDec, hx]
  · obtain ⟨hw, hk, hc⟩ := of_decide_eq_true h
    exact ⟨hw, feasible_of_covers hk hc⟩
  · rintro ⟨n, es, K⟩ ⟨hw, hf⟩
    obtain ⟨cs, hk, hc, hs⟩ := sparse_cover hw hf
    refine ⟨cs, decide_eq_true ⟨hw, hk, hc⟩, ?_⟩
    simpa using short_cover (K := K) (hk.trans hw.2.2) hs

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
