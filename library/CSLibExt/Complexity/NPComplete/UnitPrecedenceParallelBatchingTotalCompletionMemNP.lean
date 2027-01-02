/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin

/-!
# Unit parallel batching with precedence and total completion time belongs to NP

A job's positive batch number is its completion time: batch `c` starts at `c - 1`.
Unused batch numbers represent idle time. The certificate lists these numbers in job order.
The check on the decoded instance and certificate asks for unit lengths, `0 < b < n`, `0 < K`, one
positive number per job, at most `b` jobs with the same number, and a sum of at most `K`. Every
listed edge must join two jobs and lead to a larger number.

Strict increase on listed edges rules out loops. Transitivity is checked separately, since the
input must list a strict partial order, not just a set of generating edges.

A yes-instance with an encoding of `ℓ` bits has an accepted certificate of at most `ℓ (2 ℓ + 1)`
bits, since the batch numbers of a schedule with total completion time at most `K` are at most `K`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

open MetaMathlibExt BitstringEncoding
open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance Task Prec
  taskLength running)
open PrecedenceConstrainedSchedulingTotalCompletion
  (PrecedenceConstrainedSchedulingTotalCompletionFeasible)
open UnitPrecedenceParallelBatchingMakespan (WellFormed)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_list polyDecodable_nat polyDecodable_prod)

private abbrev Instance := PrecedenceConstrainedSchedulingInstance

/-! ### The check on decoded values -/

-- The check of the batch numbers `cs` against the instance `i = (lengths, b, edges, K)`.
private def check (i : Instance) (cs : List ℕ) : Bool :=
  i.1.all (fun l => decide (l = 1)) && decide (0 < i.2.1) && decide (i.2.1 < i.1.length) &&
    decide (0 < i.2.2.2) && decide (i.1.length = cs.length) && cs.all (fun c => decide (0 < c)) &&
    cs.all (fun c => decide (cs.count c ≤ i.2.1)) && decide (cs.sum ≤ i.2.2.2) &&
    i.2.2.1.all (fun p => decide (p.1 < cs.length) && decide (p.2 < cs.length) &&
      decide (cs.getD p.1 0 < cs.getD p.2 0)) &&
    i.2.2.1.all fun p => i.2.2.1.all fun q =>
      !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ i.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : Instance × List ℕ => check z.1 z.2 := by
  simp only [check, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-! ### From batch numbers to start times and back -/

private def completions {i : Instance} (σ : Task i → ℕ) : List ℕ :=
  List.ofFn fun t => σ t + 1

private theorem batch_at {i : Instance} (σ : Task i → ℕ) (t : Task i) :
    (completions (i := i) σ).getD t.val 0 = σ t + 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [completions])]
  simp [completions]

private theorem batch_size {i : Instance} (σ : Task i → ℕ) (hl : ∀ l ∈ i.1, l = 1) (u : ℕ) :
    (completions (i := i) σ).count (u + 1) = (running i σ u).card := by
  rw [completions, List.count_ofFn, running]
  congr 1
  ext t
  have ht : taskLength i t = 1 := hl _ (List.get_mem _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht]
  omega

-- The batch numbers of a feasible schedule of a well-formed instance pass the check, and their
-- encoding has at most `ℓ (2 ℓ + 1)` bits when that of the instance has `ℓ`.
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingTotalCompletionFeasible i) :
    ∃ cs, check i cs = true ∧ (bitEncode cs).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨⟨hl, hb, he, ho, hk⟩, hn⟩ := hw
  obtain ⟨σ, hcap, hprec, hsum⟩ := hf
  have one (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ _)
  simp only [one] at hprec hsum
  have len : (completions (i := i) σ).length = i.1.length := List.length_ofFn
  have hK : (completions (i := i) σ).sum ≤ i.2.2.2 := by
    simpa only [completions, List.sum_ofFn] using hsum
  refine ⟨completions (i := i) σ, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, ← imp_iff_not_or, len]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hb⟩, hn⟩, hk⟩, trivial⟩, ?_⟩, ?_⟩, hK⟩, ?_⟩, ?_⟩
    · simp [completions, List.mem_ofFn]
    · intro c hc
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hc
      exact (batch_size σ hl _).trans_le (hcap _)
    · rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb'⟩ := he _ hp
      refine ⟨⟨ha, hb'⟩, ?_⟩
      rw [batch_at (i := i) σ ⟨a, ha⟩, batch_at (i := i) σ ⟨b, hb'⟩]
      exact Nat.lt_succ_of_le (hprec ⟨a, ha⟩ ⟨b, hb'⟩ hp)
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (rfl : b = c)
      exact ho.trans ⟨a, (he _ hp).1⟩ ⟨b, (he _ hp).2⟩ ⟨d, (he _ hq).2⟩ hp hq
  · have hj := PolyRaw.length_le_encode_list i.1
    have hi : (bitEncode i).length = 2 * (bitEncode i.1).length + 1 + (2 * i.2.1.size + 1 +
        (2 * (bitEncode i.2.2.1).length + 1 + i.2.2.2.size)) := by
      simp [PolyRaw.encode_prod]
    exact (list_nat_encode_length_le _ i.2.2.2.size fun c hc =>
      Nat.size_le_size ((List.le_sum_of_mem hc).trans hK)).trans
        (Nat.mul_le_mul (by omega) (by omega))

-- Batch numbers that pass the check make the instance well formed, and starting each job one time
-- unit before its number is a feasible schedule.
private theorem sound {i : Instance} {cs : List ℕ} (h : check i cs = true) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingTotalCompletionFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, ← imp_iff_not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hb⟩, hn⟩, hk⟩, len⟩, pos⟩, hcap⟩, hsum⟩, he⟩, htr⟩ := h
  obtain ⟨σ, rfl⟩ : ∃ σ : Task i → ℕ, cs = completions σ :=
    ⟨fun t => cs[t.val] - 1, List.ext_getElem (by simp [completions, len]) fun n h _ => by
      simpa [completions] using (Nat.sub_add_cancel (pos _ (List.getElem_mem h))).symm⟩
  have one (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ _)
  have prec (a b : Task i) (hp : Prec i a b) : σ a + 1 ≤ σ b := by
    have lt := (he (a.val, b.val) hp).2
    rw [batch_at σ a, batch_at σ b] at lt
    exact Nat.le_of_lt_succ lt
  refine ⟨⟨⟨hl, hb, fun p hp => len ▸ (he p hp).1, { irrefl := ?_, trans := ?_ }, hk⟩, hn⟩,
    σ, fun u => ?_, ?_, ?_⟩
  · exact fun a hp => Nat.not_succ_le_self _ (prec a a hp)
  · exact fun a b c hab hbc => htr (a.val, b.val) hab (b.val, c.val) hbc rfl
  · rw [← batch_size σ hl]
    by_cases hc : u + 1 ∈ completions σ
    · exact hcap _ hc
    · simp [List.count_eq_zero_of_not_mem hc]
  · simpa only [one] using prec
  · simpa only [one, completions, List.sum_ofFn] using hsum

/-- **PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|ΣC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitPrecedenceParallelBatchingTotalCompletion_mem_NP :
    unitPrecedenceParallelBatchingTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
        polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ PrecedenceConstrainedSchedulingTotalCompletionFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => by simpa using complete h.1 h.2
  unfold unitPrecedenceParallelBatchingTotalCompletionDec
  cases bitDecode (α := Instance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
