/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax` belongs to NP

A certificate lists one start time per task, in task order. The verifier checks that every
size is `1` or `2`, every task starts no earlier than its release date and finishes by `K`,
and at each listed start time the sizes of the running tasks sum to at most `2`.

It suffices to check capacity at start times: if some tasks run at time `t`, choose one with
latest start time `s`. Every task running at `t` started by `s` and finishes after `t ≥ s`,
so all of them run at `s`. Conversely, a feasible schedule for a well-formed instance gives
an accepted list of start times. Each of those times is at most `K`, so the list constructed
from the schedule takes at most `n (2n + 1)` bits for a canonical instance encoding of `n` bits.

* `twoProcessorTaskSizeReleaseDates_mem_NP`: TWO-PROCESSOR TASKS WITH RELEASE DATES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-- Check that there is one start time per task, sizes are `1` or `2`, release dates and the
makespan bound are respected, and the load at every listed start time is at most `2`. -/
private def check (i : TwoProcessorTaskSizeReleaseDatesInstance) (starts : List ℕ) : Bool :=
  let jobs := i.1.zip starts
  decide (i.1.length = starts.length) &&
    i.1.all (fun (_, size, _) => decide (1 ≤ size ∧ size ≤ 2)) &&
    jobs.all (fun ((p, _, r), s) => decide (r ≤ s ∧ s + p ≤ i.2)) &&
    starts.all fun t => decide ((jobs.map fun ((p, size, _), s) =>
      if s ≤ t ∧ t < s + p then size else 0).sum ≤ 2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum

private theorem checkPoly : PolyRaw (fun z : TwoProcessorTaskSizeReleaseDatesInstance × List ℕ =>
    check z.1 z.2) := by
  simp only [check]
  fun_prop

/-- For start times indexed by the tasks, the check is equivalent to well-formedness, the
release and completion bounds for each task, and the capacity bound at each start time. -/
private theorem check_ofFn (i : TwoProcessorTaskSizeReleaseDatesInstance) (s : Fin i.1.length → ℕ) :
    check i (List.ofFn s) = true ↔
      WellFormed i ∧ (∀ j, (i.1.get j).2.2 ≤ s j ∧ s j + (i.1.get j).1 ≤ i.2) ∧
      ∀ k, ∑ j ∈ Finset.univ.filter (fun j => s j ≤ s k ∧ s k < s j + (i.1.get j).1),
        (i.1.get j).2.1 ≤ 2 := by
  have hz : i.1.zip (List.ofFn s) = List.ofFn (fun j => (i.1.get j, s j)) := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [List.get_eq_getElem]
  simp only [check, hz, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq, true_and,
    List.all_eq_true, List.forall_mem_ofFn_iff, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply,
    Finset.sum_filter, WellFormed, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound (i : TwoProcessorTaskSizeReleaseDatesInstance) (starts : List ℕ)
    (h : check i starts = true) : WellFormed i ∧ TwoProcessorTaskSizeReleaseDatesFeasible i := by
  have hl : i.1.length = starts.length := by
    by_contra hne
    simp [check, hne] at h
  obtain ⟨s, rfl⟩ : ∃ s : Fin i.1.length → ℕ, List.ofFn s = starts := by
    rw [hl]
    exact ⟨starts.get, List.ofFn_get starts⟩
  obtain ⟨hw, hs, hcap⟩ := (check_ofFn i s).mp h
  refine ⟨hw, s, hs, fun t => ?_⟩
  set F : ℕ → Finset (Fin i.1.length) := fun t =>
    Finset.univ.filter (fun j => s j ≤ t ∧ t < s j + (i.1.get j).1) with hF
  change ∑ j ∈ F t, (i.1.get j).2.1 ≤ 2
  by_cases hne : (F t).Nonempty
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (F t) s hne
    have hsub : F t ⊆ F (s k) := by
      intro j hj
      have hjk := hmax j hj
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
      omega
    exact (Finset.sum_le_sum_of_subset hsub).trans (hcap k)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeReleaseDates_mem_NP :
    twoProcessorTaskSizeReleaseDatesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ci : PolyCanonical TwoProcessorTaskSizeReleaseDatesInstance :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn
  have di : PolyDecodable TwoProcessorTaskSizeReleaseDatesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn
  refine mem_NP_of_polyRaw ci di (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ TwoProcessorTaskSizeReleaseDatesFeasible i)
    (fun x => ?_) checkPoly check_sound (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) x <;>
      simp [twoProcessorTaskSizeReleaseDatesDec, hx]
  · rintro i ⟨hw, s, hs, hcap⟩
    refine ⟨List.ofFn s, (check_ofFn i s).mpr ⟨hw, hs, fun k => hcap (s k)⟩, ?_⟩
    refine (length_bitEncode_list_le (m := i.2.size) ?_).trans ?_
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size ((Nat.le_add_right _ _).trans (hs j).2)
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_one, length_bitEncode_prod,
        BinaryNatEncoding.length_bitEncode]
      have := length_le_length_bitEncode i.1
      exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates
