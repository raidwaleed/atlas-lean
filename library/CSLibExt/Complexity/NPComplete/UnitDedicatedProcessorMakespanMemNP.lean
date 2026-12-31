/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan bound belongs to NP

A certificate is a list of natural numbers: entry `j` is the start time of task `j`, and a missing
entry reads as `0`. The check `check (i, S)` runs on the decoded instance `i` and the decoded
certificate `S`. It asks that `i` is well formed, that every task starts below the bound `K` of `i`,
and that any two different tasks with a common processor start at different times.

* `check_iff`: `check (i, S)` accepts exactly when `i` is well formed and the start times read from
  `S` form a feasible schedule of `i` with makespan at most `K`.
* `check_complete`: a well-formed instance with a feasible schedule of makespan at most `K` has an
  accepted certificate of at most `X (2 X + 1)` bits, where `X` is the length of the encoding of the
  instance.
* `unitDedicatedProcessorMakespan_mem_NP`: UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan
  bound belongs to NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a list of start times against an instance: the instance is well formed, every task
starts below the bound `K`, and any two different tasks with a common processor start at different
times. A missing entry of the list reads as `0`. -/
private def check (z : UnitDedicatedProcessorInstance × List ℕ) : Bool :=
  decide (0 < z.1.1) &&
    (z.1.2.1.all fun f =>
      !f.isEmpty && decide (f.dedup = f) && f.all fun k => decide (k < z.1.1)) &&
    decide (0 < z.1.2.2) &&
    ((List.range z.1.2.1.length).all fun j => decide (z.2.getD j 0 < z.1.2.2)) &&
    (List.range z.1.2.1.length).all fun j => (List.range z.1.2.1.length).all fun j' =>
      decide (j = j') || (!((z.1.2.1.getD j []).any fun k => decide (k ∈ z.1.2.1.getD j' [])) ||
        (decide (z.2.getD j 0 < z.2.getD j' 0) || decide (z.2.getD j' 0 < z.2.getD j 0)))

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- The check accepts `(i, S)` exactly when `i` is well formed and, with the start times read from
`S`, every task ends by the bound `K` of `i` and any two different tasks with a common processor run
in disjoint unit time intervals. -/
private theorem check_iff {i : UnitDedicatedProcessorInstance} {S : List ℕ} :
    check (i, S) = true ↔ WellFormed i ∧ (∀ j : Fin i.2.1.length, S.getD j 0 + 1 ≤ i.2.2) ∧
      ∀ j j' : Fin i.2.1.length, j ≠ j' → (∃ k ∈ i.2.1.get j, k ∈ i.2.1.get j') →
        S.getD j 0 + 1 ≤ S.getD j' 0 ∨ S.getD j' 0 + 1 ≤ S.getD j 0 := by
  have hg (j : Fin i.2.1.length) : i.2.1.get j = i.2.1.getD j [] := by simp
  simp only [check, WellFormed, hg, Fin.forall_iff, ne_eq, Fin.mk.injEq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, List.dedup_eq_self, List.mem_range, Nat.succ_le_iff,
    and_assoc, or_iff_not_imp_left, not_not]

/-- **Completeness.** A well-formed instance with a feasible schedule of makespan at most its bound
`K` has an accepted certificate whose encoding is at most `X (2 X + 1)` bits long, where `X` is the
length of the encoding of the instance. -/
private theorem check_complete {i : UnitDedicatedProcessorInstance} (hw : WellFormed i)
    (hf : UnitDedicatedProcessorMakespanFeasible i) : ∃ S, check (i, S) = true ∧
      (bitEncode S).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨s, hK, hd⟩ := hf
  refine ⟨List.ofFn s, check_iff.2 ⟨hw, by simpa using hK, by simpa using hd⟩, ?_⟩
  have h := PolyRaw.length_encode_snd_le i
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · rw [List.forall_mem_ofFn_iff]
    exact fun j => (PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hK j))).trans
      ((PolyRaw.length_encode_snd_le i.2).trans h)
  · rw [List.length_ofFn]
    exact (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le i.2).trans h)

/-- **UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan bound (`P|fixⱼ, pⱼ = 1|C_max`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem unitDedicatedProcessorMakespan_mem_NP :
    unitDedicatedProcessorMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ UnitDedicatedProcessorMakespanFeasible i) (fun x => ?_)
    polyRaw_check (fun i S h => ?_) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => by simpa using check_complete h.1 h.2
  · unfold unitDedicatedProcessorMakespanDec
    cases bitDecode (α := UnitDedicatedProcessorInstance) x <;> simp
  · obtain ⟨hw, hS⟩ := check_iff.1 h
    exact ⟨hw, fun j => S.getD j 0, hS⟩

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
