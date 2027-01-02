/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Karp's HITTING SET (exact hitting set) belongs to NP

An instance lists subsets of `0, …, r - 1`. A certificate is a list `ws` of numbers, read as the
set `W` of its entries. The check `check i ws` asks that the instance is well formed (no listed
subset repeats an entry, and every entry is below `r`), that every entry of `ws` is below `r`, and
that each listed subset has exactly one entry in `ws`.

* `check_iff`: the check passes exactly when the instance is well formed and the set of the
  entries of `ws` is as in feasibility.
* `exactHittingSet_mem_NP`: Karp's HITTING SET belongs to NP. For a well-formed instance and a set
  `W` as in feasibility, the proof uses the certificate that lists, in order, the entries of the
  listed subsets that lie in `W`. It leaves out the elements of `W` in no listed subset, and its
  encoding is no longer than that of the list of subsets (`length_bitEncode_witness_le`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

/-- The check of a certificate `ws` against a decoded instance `i`: every listed subset of `i` has
no repeated entry, only entries below `i.1`, and exactly one entry in `ws`, and every entry of `ws`
is below `i.1`. -/
private def check (i : ExactHittingSetInstance) (ws : List ℕ) : Bool :=
  i.2.all (fun s => decide (s.dedup = s) && s.all (fun x => decide (x < i.1)) &&
    decide ((s.filter fun x => decide (x ∈ ws)).length = 1)) &&
  ws.all fun x => decide (x < i.1)

private theorem check_iff {i : ExactHittingSetInstance} {ws : List ℕ} :
    check i ws = true ↔ WellFormed i ∧ (∀ x ∈ ws.toFinset, x < i.1) ∧
      ∀ s ∈ i.2, (s.filter (· ∈ ws.toFinset)).length = 1 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, List.mem_toFinset, forall_and]
  tauto

/-- The entries of the listed subsets that lie in `W`, listed in order, have an encoding no longer
than that of the list of subsets. The proof follows the bound on the certificate in
`CSLibExt.Complexity.NPComplete.SetSplittingMemNP`. -/
private theorem length_bitEncode_witness_le (sets : List (List ℕ)) (W : Finset ℕ) :
    (bitEncode (sets.flatten.filter (· ∈ W))).length ≤ (bitEncode sets).length := by
  refine (length_bitEncode_sublist List.filter_sublist).trans ?_
  induction sets with
  | nil => exact le_rfl
  | cons s sets ih =>
    rw [List.flatten_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
    omega

/-- **Karp's HITTING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactHittingSet_mem_NP :
    exactHittingSetDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ExactHittingSetFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd)) hc hd
    (fun x => ?_) (V := fun z => check z.1 z.2) ?_ ?_ Polynomial.X ?_
  · cases hx : bitDecode (α := ExactHittingSetInstance) x <;> simp [exactHittingSetDec, hx]
  · unfold check
    fun_prop
  · intro i ws h
    exact ⟨(check_iff.mp h).1, ws.toFinset, (check_iff.mp h).2⟩
  · rintro i ⟨hw, W, hWr, hW⟩
    refine ⟨i.2.flatten.filter (· ∈ W), check_iff.mpr ⟨hw, fun x hx => ?_, fun s hs => ?_⟩, ?_⟩
    · exact hWr x (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
    · rw [← hW s hs]
      refine congrArg List.length (List.filter_congr fun x hx => decide_eq_decide.mpr ?_)
      simp only [List.mem_toFinset, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
      exact and_iff_right ⟨s, hs, hx⟩
    · rw [Polynomial.eval_X, length_bitEncode_prod]
      exact (length_bitEncode_witness_le i.2 W).trans (Nat.le_add_left ..)

end MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
