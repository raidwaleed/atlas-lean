/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Single-machine chains with constant time lags and total completion time belong to NP

The certificate lists start times by chain. Missing entries read as zero. The verifier
uses the input chains to enumerate jobs by position, check for overlaps and enforce the
lag between successive jobs. It sums the completion times over those same positions.

For a feasible schedule on a well-formed instance, each job starts no later than the
bound on total completion time. Tabulating just these starts gives a polynomially short
accepted certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := SingleMachineChainsTimeLagsTotalCompletionInstance
private abbrev Table := List (List ℕ)

private def start (t : Table) (c k : ℕ) : ℕ := (t.getD c []).getD k 0

private def check (i : Input) (t : Table) : Bool :=
  (i.1.all fun r => !r.isEmpty) &&
  ((List.range i.1.length).all fun c =>
    (List.range (chainLength i c)).all fun k =>
      (List.range i.1.length).all fun d =>
        (List.range (chainLength i d)).all fun j =>
          decide ((c, k) = (d, j)) || decide (start t c k + ptime i c k ≤ start t d j) ||
            decide (start t d j + ptime i d j ≤ start t c k)) &&
  ((List.range i.1.length).all fun c =>
    (List.range (chainLength i c)).all fun k =>
      !decide (k + 1 < chainLength i c) ||
        decide (start t c k + ptime i c k + i.2.1 ≤ start t c (k + 1))) &&
  decide (((List.range i.1.length).map fun c =>
    ((List.range (chainLength i c)).map fun k => start t c k + ptime i c k).sum).sum ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : Input × Table => check z.1 z.2) := by
  unfold check chainLength start ptime
  fun_prop

-- Only the entries indexed by jobs matter, even when the table has extra rows or columns.
private theorem check_iff (i : Input) (t : Table) (S : ℕ → ℕ → ℕ)
    (hs : ∀ c < i.1.length, ∀ k < chainLength i c, start t c k = S c k) :
    check i t = true ↔ WellFormed i ∧
      (∀ c < i.1.length, ∀ k < chainLength i c, ∀ d < i.1.length, ∀ j < chainLength i d,
        (c, k) ≠ (d, j) → S c k + ptime i c k ≤ S d j ∨ S d j + ptime i d j ≤ S c k) ∧
      (∀ c < i.1.length, ∀ k, k + 1 < chainLength i c →
        S c k + ptime i c k + i.2.1 ≤ S c (k + 1)) ∧
      (∑ c ∈ Finset.range i.1.length, ∑ k ∈ Finset.range (chainLength i c),
        (S c k + ptime i c k)) ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.isEmpty_eq_false_iff, List.mem_range, decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc, or_assoc, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · simp +contextual only [hs, or_iff_not_imp_left, ne_eq]
  · refine forall_congr' fun c => forall_congr' fun hc => forall_congr' fun k => ?_
    by_cases hk : k + 1 < chainLength i c
    · have hk' := Nat.lt_of_succ_lt hk
      simp [hk, hk', hs c hc k hk', hs c hc _ hk]
    · simp [hk]
  · apply iff_of_eq
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hs c (Finset.mem_range.mp hc) k (Finset.mem_range.mp hk)]

private def matrix (i : Input) (S : ℕ → ℕ → ℕ) : Table :=
  (List.range i.1.length).map fun c => (List.range (chainLength i c)).map (S c)

private theorem short (i : Input) (S : ℕ → ℕ → ℕ)
    (h : ∀ c < i.1.length, ∀ k < chainLength i c, S c k ≤ i.2.2) :
    (bitEncode (matrix i S)).length ≤
      (bitEncode i).length * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  let n := (bitEncode i).length
  have hi := PolyRaw.length_encode_fst_le i
  have hK := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine (PolyRaw.length_encode_list_le _ (n * (2 * n + 1)) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have hc' := List.mem_range.mp hc
    refine (PolyRaw.length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      exact (PolyRaw.length_encode_nat_mono (h c hc' k (List.mem_range.mp hk))).trans hK
    · rw [List.length_map, List.length_range, chainLength, List.getD_eq_getElem _ _ hc']
      exact (PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.getElem_mem hc')).trans hi)
  · simp only [matrix, List.length_map, List.length_range]
    exact (PolyRaw.length_le_encode_list _).trans hi

/-- **SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem singleMachineChainsTimeLagsTotalCompletion_mem_NP :
    singleMachineChainsTimeLagsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have ht : PolyCanonical Table := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd : PolyDecodable Table := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i : Input => WellFormed i ∧ SingleMachineChainsTimeLagsTotalCompletionFeasible i)
    (polyCanonical_prod ht (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    ht hd (fun x => ?_) polyCheck (fun i t h => ?_)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [singleMachineChainsTimeLagsTotalCompletionDec, hx]
  · obtain ⟨hw, hf⟩ := (check_iff i t (start t) (fun _ _ _ _ => rfl)).mp h
    exact ⟨hw, start t, hf⟩
  · obtain ⟨hw, S, hno, hlag, hbound⟩ := h
    refine ⟨matrix i S, (check_iff i _ S ?_).mpr ⟨hw, hno, hlag, hbound⟩, ?_⟩
    · intro c hc k hk
      unfold start matrix
      rw [List.getD_eq_getElem _ [] (by simpa using hc), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      apply short
      intro c hc k hk
      refine le_trans (Nat.le_add_right _ (ptime i c k)) (le_trans ?_ hbound)
      calc
        _ ≤ ∑ j ∈ Finset.range (chainLength i c), (S c j + ptime i c j) :=
          Finset.single_le_sum_of_canonicallyOrdered (f := fun j => S c j + ptime i c j)
            (Finset.mem_range.mpr hk)
        _ ≤ _ := Finset.single_le_sum_of_canonicallyOrdered
          (f := fun d => ∑ j ∈ Finset.range (chainLength i d), (S d j + ptime i d j))
          (Finset.mem_range.mpr hc)

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
