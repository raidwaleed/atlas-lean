/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UniformSparsestCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UNIFORM SPARSEST CUT belongs to NP

The certificate lists vertices of one side. Counting only last occurrences gives its set
cardinality and also lets us check that the input has no repeated edges. A third count gives
the number of crossing edges. The verifier never enumerates the vertex range: its upper bound
is binary. If a feasible side has more vertices than there are edge endpoints, it contains
an isolated vertex whose singleton is also feasible.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private def validCut (i : UniformSparsestCutInstance) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < i.1) ∧ 0 < S.card ∧ S.card < i.1 ∧
    cutSize i S * i.2.2.2 ≤ i.2.2.1 * (S.card * (i.1 - S.card))

private def verify (i : UniformSparsestCutInstance) (vs : List ℕ) : Bool :=
  @decide (WellFormed i ∧ validCut i vs.toFinset) (by unfold WellFormed validCut; infer_instance)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw fun z : UniformSparsestCutInstance × List ℕ =>
    verify z.1 z.2 := by
  simp only [verify, WellFormed, validCut, cutSize, List.mem_toFinset, List.card_toFinset,
    List.nodup_iff_length_dedup_eq, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

-- A large side contains a vertex missed by both endpoint projections. Keeping only that
-- vertex gives a nontrivial cut of size zero, even when the vertex range is exponentially big.
private theorem smallCut {i : UniformSparsestCutInstance} (h : UniformSparsestCutFeasible i) :
    ∃ S, validCut i S ∧ S.card ≤ 2 * i.2.1.length + 1 := by
  obtain ⟨S, hS⟩ := h
  by_cases hc : S.card ≤ 2 * i.2.1.length + 1
  · exact ⟨S, hS, hc⟩
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have he : ends.toFinset.card < S.card := by
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    simp only [ends, List.length_append, List.length_map]
    omega
  obtain ⟨v, hv, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  have hz : cutSize i {v} = 0 := by
    unfold cutSize
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro e hem
    have h₁ : e.1 ≠ v := fun heq => hn (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, hem, heq⟩)))
    have h₂ : e.2 ≠ v := fun heq => hn (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, hem, heq⟩)))
    simp [h₁, h₂]
  have hvn := hS.1 v hv
  have hn' : 1 < i.1 := by have := hS.2.2.1; omega
  exact ⟨{v}, by simp [validCut, hvn, hn', hz], by simp⟩

private theorem fits {i : UniformSparsestCutInstance} {S : Finset ℕ}
    (h : validCut i S) (hc : S.card ≤ 2 * i.2.1.length + 1) :
    (bitEncode S.toList).length ≤ (bitEncode i).length ^ 2 := by
  have hbits := PolyRaw.length_encode_list_le S.toList (bitEncode i.1).length fun v hv =>
    PolyRaw.length_encode_nat_mono (h.1 v (Finset.mem_toList.mp hv)).le
  apply hbits.trans
  have hlen := PolyRaw.length_le_encode_list i.2.1
  rw [Finset.length_toList, sq, PolyRaw.length_encode_prod i, PolyRaw.length_encode_prod i.2]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **UNIFORM SPARSEST CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem uniformSparsestCut_mem_NP :
    uniformSparsestCutDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UniformSparsestCutFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc) hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd) hd))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyVerify ?_ (Polynomial.X ^ 2) ?_
  · intro x
    cases h : bitDecode (α := UniformSparsestCutInstance) x <;> simp [uniformSparsestCutDec, h]
  · intro i vs hv
    simp only [verify, decide_eq_true_eq] at hv
    exact ⟨hv.1, vs.toFinset, hv.2⟩
  · rintro i ⟨hi, hf⟩
    obtain ⟨S, hs, hcard⟩ := smallCut hf
    refine ⟨S.toList, ?_, ?_⟩
    · simpa only [verify, decide_eq_true_eq, Finset.toList_toFinset] using And.intro hi hs
    · rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact fits hs hcard

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
