/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Three-processor no-wait flow-shop scheduling belongs to NP

For a well-formed instance, a no-wait schedule is determined by the first start of each job.
Adding the lengths of the first `p` tasks gives the boundary after those tasks. The verifier
checks deadlines and compares jobs by index on each processor, requiring distinct starts even
for zero-duration tasks. A feasible schedule supplies one first start per job, each at most
the deadline, so a yes-instance of canonical encoded length `n` has an accepted certificate
of encoded length at most `n * (2 * n + 1)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

open MetaMathlibExt BitstringEncoding
open NoWaitFlowShopScheduling (NoWaitFlowShopSchedulingInstance NoWaitFlowShopSchedulingFeasible
  taskLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def boundary (jobs : List (List ℕ)) (starts : List ℕ) (p j : ℕ) : ℕ :=
  starts.getD j 0 + ((jobs.getD j []).take p).sum

private def check (i : NoWaitFlowShopSchedulingInstance) (starts : List ℕ) : Bool :=
  let jobs := i.2.1
  let t := boundary jobs starts
  decide (i.1 = 3) && decide (0 < i.2.2) && jobs.all (fun job => decide (job.length = 3)) &&
    decide (starts.length = jobs.length) &&
    (List.range 3).all fun p => (List.range jobs.length).all fun j =>
      decide (t (p + 1) j ≤ i.2.2) && (List.range jobs.length).all fun k =>
        (!decide (t p j = t p k) || decide (j = k)) &&
        (!decide (t p j < t p k) || decide (t (p + 1) j ≤ t p k))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck :
    PolyRaw (fun z : NoWaitFlowShopSchedulingInstance × List ℕ => check z.1 z.2) := by
  simp only [check, boundary]
  fun_prop

private theorem check_iff (m D : ℕ) (jobs : List (List ℕ)) (starts : List ℕ) :
    check (m, jobs, D) starts = true ↔
      m = 3 ∧ 0 < D ∧ (∀ job ∈ jobs, job.length = 3) ∧ starts.length = jobs.length ∧
      let t := boundary jobs starts
      ∀ (p : Fin 3) (j : Fin jobs.length), t (p.val + 1) j ≤ D ∧
        ∀ k : Fin jobs.length, (t p j = t p k → j = k) ∧
          (t p j < t p k → t (p.val + 1) j ≤ t p k) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Fin.forall_iff, Fin.mk.injEq,
    imp_iff_not_or, and_assoc]

private theorem boundary_succ {jobs : List (List ℕ)} (hlen : ∀ job ∈ jobs, job.length = 3)
    (starts : List ℕ) (D : ℕ) (p : Fin 3) (j : Fin jobs.length) :
    boundary jobs starts (p.val + 1) j =
      boundary jobs starts p j + taskLength (3, jobs, D) p j := by
  have hp : p.val < jobs[j.val].length := by rw [hlen _ (List.getElem_mem j.isLt)]; exact p.isLt
  simp only [boundary, taskLength, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem,
    List.sum_take_succ _ _ hp, List.getD_eq_getElem _ _ hp, Nat.add_assoc]

private theorem sound (i : NoWaitFlowShopSchedulingInstance) (starts : List ℕ)
    (hc : check i starts = true) : WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨rfl, hd, hlen, -, h⟩ := (check_iff _ _ _ _).mp hc
  let σ (p : Fin 3) (j : Fin jobs.length) := boundary jobs starts p j
  have step := boundary_succ hlen starts D
  have hn (j : Fin jobs.length) (p q : Fin 3) (he : q.val = p.val + 1) :
      σ q j = σ p j + taskLength (3, jobs, D) p j := by
    unfold σ
    rw [he, step]
  refine ⟨⟨⟨Nat.succ_pos 2, hlen, hd⟩, rfl⟩, σ, ⟨⟨?_, ?_, ?_, ?_⟩,
    fun j p q he => (hn j p q he).symm.le⟩, hn⟩
  · exact fun p j k => ((h p j).2 k).1
  · intro p j k hlt
    exact (step p k).symm.le.trans (((h p k).2 j).2 hlt)
  · intro j p q hpq
    have mono : Monotone fun n => boundary jobs starts n j :=
      fun _ _ hle => Nat.add_le_add le_rfl (List.monotone_sum_take _ hle)
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rw [← step p j] at ht
    rw [← step q j] at ht'
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact ht.2.not_ge ((mono (show p.val + 1 ≤ q.val from hlt)).trans ht'.1)
    · exact ht'.2.not_ge ((mono (show q.val + 1 ≤ p.val from hlt)).trans ht.1)
  · exact fun p j => (step p j).symm.le.trans (h p j).1

private theorem complete (i : NoWaitFlowShopSchedulingInstance)
    (hi : WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i) :
    ∃ starts, check i starts = true ∧
      (bitEncode starts).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨⟨⟨-, hlen, hd⟩, hm⟩, hf⟩ := hi
  change m = 3 at hm
  subst m
  obtain ⟨σ, ⟨⟨hinj, hsep, -, hend⟩, -⟩, hn⟩ := hf
  change Fin 3 → Fin jobs.length → ℕ at σ
  let starts := List.ofFn (σ 0)
  have start (p : Fin 3) (j : Fin jobs.length) : boundary jobs starts p j = σ p j := by
    induction p using Fin.induction with
    | zero => simp [boundary, starts]
    | succ p ih =>
      rw [hn j p.castSucc p.succ rfl, ← ih]
      exact boundary_succ hlen starts D p.castSucc j
  refine ⟨starts, (check_iff _ _ _ _).mpr ⟨rfl, hd, hlen, List.length_ofFn, ?_⟩, ?_⟩
  · dsimp only
    intro p j
    rw [boundary_succ hlen starts D, start]
    refine ⟨hend p j, fun k => ?_⟩
    rw [start]
    exact ⟨fun he => hinj p he, hsep p k j⟩
  · let i : NoWaitFlowShopSchedulingInstance := (3, jobs, D)
    have hj : jobs.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list jobs).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine (PolyRaw.length_encode_list_le starts (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.le.trans hj))
    intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    have hs : σ 0 j ≤ D := (Nat.le_add_right _ _).trans (hend 0 j)
    exact (PolyRaw.length_encode_nat_mono hs).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))

/-- **THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorNoWaitFlowShop_mem_NP :
    threeProcessorNoWaitFlowShopDec ∈ Cslib.Complexity.NP := by
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
      (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
      ?_ polyCheck sound (X * (C 2 * X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := NoWaitFlowShopSchedulingInstance) x <;>
      simp [threeProcessorNoWaitFlowShopDec, hx]
  · simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] using complete

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
