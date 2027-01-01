/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Flatten

/-!
# EDGE DOMINATING SET belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of edges. The check `check i D` asks that
`D` has at most `K` entries, that every entry of `D` is an entry of `E`, and that every entry of
`E` shares an endpoint with some entry of `D`. The verifier also checks that the instance is
well formed.

On a well-formed instance, the entries of `E` that occur in a passing `D` form a dominating
sublist of length at most `K`. Conversely, a yes-instance has such a sublist, which passes the
check and whose encoding is no longer than the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- Two edges meet: an entry of `d` equals an entry of `e`. -/
private def meets (d e : ℕ × ℕ) : Bool :=
  decide (d.1 = e.1) || decide (d.1 = e.2) || decide (d.2 = e.1) || decide (d.2 = e.2)

/-- The check of a list `D` of edges against a decoded instance `(n, E, K)`: `D` has at most `K`
entries, each entry of `D` is an entry of `E`, and each entry of `E` meets some entry of `D`. -/
private def check (i : EdgeDominatingSetInstance) (D : List (ℕ × ℕ)) : Bool :=
  !decide (i.2.2 < D.length) &&
    D.all (fun d => i.2.1.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) &&
    i.2.1.all fun e => D.any fun d => meets d e

/-- **Soundness.** On a well-formed instance, a passing certificate `D` makes the instance
feasible: the entries of `E` that occur in `D` form a dominating sublist with at most `K`
entries. -/
private theorem check_sound {i : EdgeDominatingSetInstance} {D : List (ℕ × ℕ)}
    (hw : WellFormed i) (h : check i D = true) : EdgeDominatingSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hmem⟩, hdom⟩ := h
  have hsub : ∀ d ∈ D, d ∈ E := fun d hd => by
    obtain ⟨e, he, h₁, h₂⟩ := hmem d hd
    rwa [← Prod.ext h₁ h₂]
  refine ⟨E.filter (fun e => decide (e ∈ D)), List.filter_sublist, ?_, fun e he => ?_⟩
  · have hs : E.filter (fun e => decide (e ∈ D)) ⊆ D := fun e he => by
      simpa using (List.mem_filter.1 he).2
    exact ((hw.1.filter _).subperm hs).length_le.trans hlen
  · obtain ⟨d, hd, hm⟩ := hdom e he
    refine ⟨d, List.mem_filter.2 ⟨hsub d hd, by simpa using hd⟩, ?_⟩
    simpa [meets, or_assoc] using hm

/-- **Completeness.** A sublist `D` of `E` with at most `K` entries that meets every entry of `E`
passes the check. -/
private theorem check_complete {i : EdgeDominatingSetInstance} {D : List (ℕ × ℕ)}
    (hsub : D.Sublist i.2.1) (hlen : D.length ≤ i.2.2)
    (hdom : ∀ e ∈ i.2.1, ∃ d ∈ D, d.1 = e.1 ∨ d.1 = e.2 ∨ d.2 = e.1 ∨ d.2 = e.2) :
    check i D = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlen, fun d hd => ⟨d, hsub.subset hd, rfl, rfl⟩⟩, fun e he => ?_⟩
  obtain ⟨d, hd, h⟩ := hdom e he
  exact ⟨d, hd, by simpa [meets, or_assoc] using h⟩

/-! ### The verifier -/

/-- On a decoded instance and edge list, check well-formedness of the instance and run `check`
on the list. -/
private def verify (z : EdgeDominatingSetInstance × List (ℕ × ℕ)) : Bool :=
  let i := z.1
  let E := i.2.1
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
    check i z.2

private theorem verify_iff (i : EdgeDominatingSetInstance) (D : List (ℕ × ℕ)) :
    verify (i, D) = true ↔ WellFormed i ∧ check i D = true := by
  simp only [verify, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, and_assoc]

private theorem polyVerify : PolyRaw verify := by
  unfold verify check meets
  fun_prop

/-- **EDGE DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem edgeDominatingSet_mem_NP :
    edgeDominatingSetDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EdgeDominatingSetFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd ?_ polyVerify ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := EdgeDominatingSetInstance) x <;> simp [edgeDominatingSetDec, hx]
  · intro i D h
    obtain ⟨hw, hcheck⟩ := (verify_iff i D).mp h
    exact ⟨hw, check_sound hw hcheck⟩
  · rintro i ⟨hw, D, hsub, hlen, hdom⟩
    refine ⟨D, (verify_iff i D).mpr ⟨hw, check_complete hsub hlen hdom⟩, ?_⟩
    rw [Polynomial.eval_X]
    refine le_trans ?_ ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    rw [PolyRaw.encode_list, PolyRaw.encode_list]
    exact ((hsub.map bitEncode).map delimit).flatten.length_le

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
