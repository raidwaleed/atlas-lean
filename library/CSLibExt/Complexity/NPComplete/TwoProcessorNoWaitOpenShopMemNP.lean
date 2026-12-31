/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING belongs to NP

TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING
(`MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop.twoProcessorNoWaitOpenShopDec`)
belongs to `Cslib.Complexity.NP`.

## Implementation notes

A certificate lists, for each processor, the starts of the tasks on that processor in the order of
the jobs; a missing entry reads as `0`, and further entries are ignored. The check on a decoded
instance and a decoded certificate asks that there are two processors, that the deadline is
positive and that every job has two tasks; that the two tasks of each job run back to back in one
of the two orders and end by the deadline; and that on each processor any two different jobs have
different starts, the task that starts first ending by the start of the other. For two processors
the back-to-back condition already makes the two task intervals of a job disjoint.

The check is polynomial-time on decoded values, so
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` gives membership in NP. The starts of a
schedule that meets the deadline are at most the deadline, so a yes-instance has an accepted
certificate whose encoded length is at most quadratic in that of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

-- The start of the task of job `j` on processor `p` in the certificate `c`, or `0` if `c` has no
-- such entry.
private def start (c : List (List ℕ)) (p j : ℕ) : ℕ := (c.getD p []).getD j 0

-- The end of that task, for the jobs `jobs`.
private def stop (jobs c : List (List ℕ)) (p j : ℕ) : ℕ :=
  start c p j + (jobs.getD j []).getD p 0

-- The check on an instance `i = (m, jobs, D)` and a certificate `c`.
private def check (i : OpenShopSchedulingInstance) (c : List (List ℕ)) : Bool :=
  decide (i.1 = 2) && decide (0 < i.2.2) && (i.2.1.all fun job => decide (job.length = 2)) &&
    (List.range i.2.1.length).all fun j =>
      (decide (start c 1 j = stop i.2.1 c 0 j) || decide (start c 0 j = stop i.2.1 c 1 j)) &&
      [0, 1].all fun p => !decide (i.2.2 < stop i.2.1 c p j) &&
        (List.range i.2.1.length).all fun k => decide (j = k) ||
          (!decide (start c p j = start c p k) &&
            (!decide (start c p k < start c p j) || !decide (start c p j < stop i.2.1 c p k)))

private theorem polyCheck :
    PolyRaw fun z : OpenShopSchedulingInstance × List (List ℕ) => check z.1 z.2 := by
  unfold check stop start
  fun_prop

-- With two processors, the check accepts exactly the certificates whose starts form a feasible
-- schedule of a well-formed instance.
private theorem check_iff {jobs c : List (List ℕ)} {D : ℕ} :
    check (2, jobs, D) c = true ↔ WellFormed (2, jobs, D) ∧
      IsOpenShopSchedule (2, jobs, D) (fun p j => start c p j) ∧
      ∀ j : Fin jobs.length, ∃ p q : Fin 2, p ≠ q ∧
        start c q j = start c p j + taskLength (2, jobs, D) p j := by
  have hstop (p : Fin 2) (j : Fin jobs.length) :
      start c p j + taskLength (2, jobs, D) p j = stop jobs c p j := by
    simp [stop, taskLength]
  have hle (p j : ℕ) : start c p j ≤ stop jobs c p j := Nat.le_add_right _ _
  simp only [check, WellFormed, NoWaitFlowShopScheduling.WellFormed, IsOpenShopSchedule, hstop,
    Set.Ico_disjoint_Ico, Function.Injective, Fin.forall_fin_two, Fin.exists_fin_two,
    Fin.forall_iff (n := jobs.length), Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range,
    List.forall_mem_cons]
  grind (splits := 15)

/-! ### Membership in NP -/

-- The certificate of the starts `σ p j` of the tasks of `n` jobs on two processors.
private def certificate {n : ℕ} (σ : Fin 2 → Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun p => List.ofFn (σ p)

private theorem start_certificate {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (p : Fin 2) (j : Fin n) :
    start (certificate σ) p j = σ p j := by
  fin_cases p <;> simp [start, certificate]

-- If all starts `σ p j` are at most the deadline, then their certificate has encoded length at most
-- `2 (2 N (2 N + 1) + 1)`, where `N` is the encoded length of the instance.
private theorem length_certificate_le {i : OpenShopSchedulingInstance}
    {σ : Fin 2 → Fin i.2.1.length → ℕ} (hσ : ∀ p j, σ p j ≤ i.2.2) :
    (bitEncode (certificate σ)).length ≤
      2 * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  have hn := PolyRaw.length_le_encode_list i.2.1
  have hi := PolyRaw.length_encode_prod i
  rw [PolyRaw.length_encode_prod i.2] at hi
  refine PolyRaw.length_encode_list_le (certificate σ) _ fun row hrow => ?_
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hrow
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun s hs => ?_).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
  exact (PolyRaw.length_encode_nat_mono (hσ p j)).trans (by omega)

/-- **TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitOpenShop_mem_NP :
    twoProcessorNoWaitOpenShopDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list (polyCanonical_list cn)
  have dn := polyDecodable_nat
  have dl := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (α := OpenShopSchedulingInstance)
    (polyCanonical_prod cn (polyCanonical_prod cl cn))
    (polyDecodable_prod dn (polyDecodable_prod dl dn)) cl dl
    (P := fun i => WellFormed i ∧ TwoProcessorNoWaitOpenShopFeasible i) (fun x => ?_) polyCheck
    ?_ (2 * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · cases h : bitDecode (α := OpenShopSchedulingInstance) x <;>
      simp [twoProcessorNoWaitOpenShopDec, h]
  · rintro ⟨m, jobs, D⟩ c h
    obtain rfl : m = 2 := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    exact ⟨(check_iff.mp h).1, _, (check_iff.mp h).2⟩
  · rintro ⟨m, jobs, D⟩ ⟨hw, σ, hs, hnw⟩
    obtain rfl : m = 2 := hw.2
    refine ⟨certificate σ, check_iff.mpr ?_, ?_⟩
    · simp only [start_certificate]
      exact ⟨hw, hs, hnw⟩
    · simpa using length_certificate_le (i := (2, jobs, D)) fun p j =>
        (Nat.le_add_right _ _).trans (hs.2.2.2 p j)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
