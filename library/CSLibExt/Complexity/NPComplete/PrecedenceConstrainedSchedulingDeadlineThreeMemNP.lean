/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# PRECEDENCE CONSTRAINED SCHEDULING with deadline three belongs to NP

The verifier checks that all tasks have unit length, the processor count is positive and the
bound on completion time is three. It reads one start time per task in task order. Each start
time must be below three and occur at most as often as there are processors: for unit tasks,
those starting at a time are exactly those running then. Each listed edge must name two tasks
with strictly increasing start times, and the edge list must be closed under composition.

For a well-formed, feasible instance, listing the start times of a feasible schedule gives an
accepted witness whose encoding uses at most five bits per task.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def check (i : PrecedenceConstrainedSchedulingInstance) (s : List ℕ) : Bool :=
  decide ((∀ l ∈ i.1, l = 1) ∧ 0 < i.2.1 ∧ i.2.2.2 = 3 ∧ i.1.length = s.length ∧
    (∀ t ∈ s, t < 3 ∧ s.count t ≤ i.2.1) ∧
    (∀ p ∈ i.2.2.1, p.1 < i.1.length ∧ p.2 < i.1.length ∧ s.getD p.1 0 < s.getD p.2 0) ∧
    ∀ p ∈ i.2.2.1, ∀ q ∈ i.2.2.1, p.2 ≠ q.1 ∨ (p.1, q.2) ∈ i.2.2.1)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : PrecedenceConstrainedSchedulingInstance × List ℕ => check z.1 z.2) := by
  simp only [check, Bool.decide_and, List.decide_forall_mem, Bool.decide_or, ne_eq, decide_not,
    List.count_eq_length_filter, beq_eq_decide]
  fun_prop

-- For unit tasks, running at `t` is the same as starting at `t`.
private theorem running_count {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ) (t : ℕ) :
    (running i σ t).card = (List.ofFn σ).count t := by
  rw [List.count_ofFn]
  congr 1
  ext a
  have ha : taskLength i a = 1 := hl _ (List.get_mem _ a)
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, ha]
  omega

private theorem sound {i : PrecedenceConstrainedSchedulingInstance} {s : List ℕ}
    (h : check i s = true) : WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp only [check, decide_eq_true_eq, ne_eq, ← imp_iff_not_or] at h
  obtain ⟨hl, hm, hd, hn, hc, hp, ht⟩ := h
  let σ : Task i → ℕ := fun a => s.getD a.val 0
  have hrep : List.ofFn σ = s := by
    refine List.ext_getElem (by simpa using hn) fun j _ hj => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj
  have hlt (a b : Task i) (hab : Prec i a b) : σ a < σ b := (hp (a.val, b.val) hab).2.2
  have order : IsStrictOrder (Task i) (Prec i) := {
    irrefl := fun a ha => lt_irrefl _ (hlt a a ha)
    trans := fun a b c hab hbc => ht (a.val, b.val) hab (b.val, c.val) hbc rfl }
  have hunit (a : Task i) : taskLength i a = 1 := hl _ (List.get_mem _ a)
  refine ⟨⟨⟨hl, hm, fun p h => ⟨(hp p h).1, (hp p h).2.1⟩, order, by omega⟩, hd⟩,
    σ, fun t => ?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [running_count hl, hrep]
    by_cases hmem : t ∈ s
    · exact (hc t hmem).2
    · simp [List.count_eq_zero_of_not_mem hmem]
  · rw [hd, hunit]
    exact (hc (σ a) (by rw [← hrep]; exact List.mem_ofFn.mpr ⟨a, rfl⟩)).1
  · rw [hunit]
    exact hlt a b hab

private theorem complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ s, check i s = true ∧ (bitEncode s).length ≤ 5 * i.1.length := by
  obtain ⟨⟨hl, hm, he, ho, -⟩, hd⟩ := hw
  obtain ⟨σ, hc, hdue, hp⟩ := hf
  have hunit (a : Task i) : taskLength i a = 1 := hl _ (List.get_mem _ a)
  have hσ (a : Task i) : σ a < 3 := by
    simpa only [hunit, hd, Nat.succ_le_iff] using hdue a
  refine ⟨List.ofFn σ, ?_, ?_⟩
  · simp only [check, decide_eq_true_eq, ne_eq, ← imp_iff_not_or]
    refine ⟨hl, hm, hd, List.length_ofFn.symm, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
      exact ⟨hσ a, (running_count hl σ _).symm.trans_le (hc _)⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := he _ hab
      refine ⟨ha, hb, ?_⟩
      have h := hp ⟨a, ha⟩ ⟨b, hb⟩ hab
      rw [hunit] at h
      rw [List.getD_eq_getElem _ _ (by simpa using ha),
        List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_ofFn, List.getElem_ofFn]
      exact h
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd (hbc : b = c)
      subst c
      exact ho.trans ⟨a, (he _ hab).1⟩ ⟨b, (he _ hab).2⟩ ⟨d, (he _ hcd).2⟩ hab hcd
  · have hbits (t : ℕ) (ht : t ∈ List.ofFn σ) : (bitEncode t).length ≤ 2 := by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
      exact PolyRaw.length_encode_nat_mono (b := 2) (Nat.le_of_lt_succ (hσ a))
    simpa only [List.length_ofFn, Nat.mul_comm] using
      PolyRaw.length_encode_list_le (List.ofFn σ) 2 hbits

/-- **PRECEDENCE CONSTRAINED SCHEDULING (deadline 3) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSchedulingDeadlineThree_mem_NP :
    precedenceConstrainedSchedulingDeadlineThreeDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list polyCanonical_nat
  have hdec := polyDecodable_list polyDecodable_nat
  have hcanEdges := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hdecEdges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i)
    (polyCanonical_prod hcan (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hcanEdges polyCanonical_nat)))
    (polyDecodable_prod hdec (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hdecEdges polyDecodable_nat)))
    hcan hdec ?_ polyCheck (fun _ _ h => sound h) (Polynomial.C 5 * Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x <;>
      simp [precedenceConstrainedSchedulingDeadlineThreeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, hs, hlen⟩ := complete hw hf
    refine ⟨s, hs, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hlen.trans (Nat.mul_le_mul_left _
      ((PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)))

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
