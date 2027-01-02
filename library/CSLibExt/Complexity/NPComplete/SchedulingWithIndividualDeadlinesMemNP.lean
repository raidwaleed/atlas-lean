/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP

A certificate for an instance `(m, P, D)` with `n` tasks is a list `S` of natural numbers, whose
entry at position `t` is the start time `σ(t)` of task `t`; a missing entry is read as `0`. The
check `Check i S` on a decoded instance `i` asks that

* there is a processor, `0 < m`;
* every listed pair `(t, t')` names two tasks with `σ(t) < σ(t')`, and for every listed pair
  `(t', t'')` the pair `(t, t'')` is listed;
* for every task `t`, `σ(t) < d(t)` and at most `m` tasks start at the time `σ(t)`.

A unit task runs at its start time only, so the last condition says that at most `m` tasks run at
any time. The check has no separate tests that no pair `(t, t)` is listed and that every deadline
is positive: the first follows from `σ(t) < σ(t')`, the second from `σ(t) < d(t)`.

* `polyRaw_check`: the check is raw polynomial-time (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `check_iff`: the check passes exactly when the instance is well formed and the first `n` entries
  of `S`, a missing one read as `0`, are the start times of a feasible schedule.
* `exists_certificate`: a well-formed instance with a feasible schedule, whose canonical encoding
  has length `N`, has an accepted certificate with an encoding of length at most `N (2 N + 1)`.
* `schedulingWithIndividualDeadlines_mem_NP`: SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP,
  by the shared theorem `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

## Credits

The layout, a check on decoded instances followed by the final proof, follows
`ConjunctiveBooleanQueryMemNP.lean`. The test of the processor bound, which counts for each start
time the tasks that share it, follows the multiplicity check of `KAnonymityMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The check of a list `S` of start times, a missing one read as `0`, against a decoded instance
`i = (m, P, D)`. -/
private abbrev Check (i : SchedulingWithIndividualDeadlinesInstance) (S : List ℕ) : Prop :=
  0 < i.1 ∧
    (∀ p ∈ i.2.1, p.1 < i.2.2.length ∧ p.2 < i.2.2.length ∧ S.getD p.1 0 < S.getD p.2 0 ∧
      ∀ q ∈ i.2.1, p.2 ≠ q.1 ∨ (p.1, q.2) ∈ i.2.1) ∧
    ∀ t ∈ List.range i.2.2.length, S.getD t 0 < i.2.2.getD t 0 ∧
      ((List.range i.2.2.length).filter fun s => S.getD s 0 = S.getD t 0).length ≤ i.1

attribute [local fun_prop] PolyRaw.le in
-- The check is raw polynomial-time.
private theorem polyRaw_check :
    PolyRaw fun z : SchedulingWithIndividualDeadlinesInstance × List ℕ =>
      decide (Check z.1 z.2) := by
  simp only [Check, ne_eq, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- The check passes exactly when the instance is well formed and the entries of `S` at the
positions of the tasks, a missing one read as `0`, are the start times of a feasible schedule. -/
private theorem check_iff {i : SchedulingWithIndividualDeadlinesInstance} {S : List ℕ} :
    Check i S ↔ WellFormed i ∧ (∀ u, (running i (fun t => S.getD t 0) u).card ≤ i.1) ∧
      (∀ t t', Prec i t t' → S.getD t 0 + 1 ≤ S.getD t' 0) ∧
      ∀ t : Task i, S.getD t 0 + 1 ≤ deadline i t := by
  have hcard (u : ℕ) : (running i (fun t => S.getD t 0) u).card =
      ((List.range i.2.2.length).filter fun s => S.getD s 0 = u).length := by
    simp only [running, Nat.lt_succ_iff, ← le_antisymm_iff, Finset.card_filter]
    rw [Fin.sum_univ_eq_sum_range fun t => if S.getD t 0 = u then 1 else 0, ← Finset.card_filter]
    rfl
  constructor
  · rintro ⟨hm, hP, hD⟩
    simp only [List.mem_range] at hD
    refine ⟨⟨hm, fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩,
      { irrefl := fun t h => (hP _ h).2.2.1.false
        trans := fun _ _ _ h h' => ((hP _ h).2.2.2 _ h').resolve_left (not_not.2 rfl) },
      fun d hd => ?_⟩, fun u => ?_, fun t t' h => (hP _ h).2.2.1, fun t => (hD t t.2).1⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hd
      exact (Nat.zero_le _).trans_lt ((hD t ht).1.trans_eq (List.getD_eq_getElem _ _ ht))
    · rw [hcard]
      by_contra! h
      obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos ((Nat.zero_le _).trans_lt h)
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
      exact absurd (ht.2 ▸ (hD t ht.1).2) h.not_ge
  · rintro ⟨⟨hm, hP, hO, -⟩, hc, hp, hd⟩
    refine ⟨hm, fun p h => ?_, fun t ht => ⟨hd ⟨t, List.mem_range.1 ht⟩, hcard _ ▸ hc _⟩⟩
    obtain ⟨h₁, h₂⟩ := hP p h
    refine ⟨h₁, h₂, hp ⟨_, h₁⟩ ⟨_, h₂⟩ h, fun q hq => or_iff_not_imp_left.2 fun he => ?_⟩
    exact hO.trans ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, (hP q hq).2⟩ h
      (show (p.2, q.2) ∈ i.2.1 from not_not.1 he ▸ hq)

/-- A well-formed instance with a feasible schedule, whose canonical encoding has length `N`, has a
certificate that passes the check and has an encoding of length at most `N (2 N + 1)`: the list of
the start times. -/
private theorem exists_certificate (i : SchedulingWithIndividualDeadlinesInstance)
    (h : WellFormed i ∧ SchedulingWithIndividualDeadlinesFeasible i) :
    ∃ S, decide (Check i S) = true ∧ (bitEncode S).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, σ, hσ⟩ := h
  have hget (t : Task i) : (List.ofFn σ).getD t 0 = σ t := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn σ, decide_eq_true (check_iff.2 ⟨hw, by simpa only [hget] using hσ⟩), ?_⟩
  have hD : (bitEncode i.2.2).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun s hs => ?_).trans ?_
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hs
    have ht : σ t ≤ i.2.2[t] := by
      simpa [deadline] using (Nat.le_succ _).trans (hσ.2.2 t)
    exact (PolyRaw.length_encode_nat_mono ht).trans
      ((PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans hD)
  · simpa using (PolyRaw.length_le_encode_list i.2.2).trans hD

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem schedulingWithIndividualDeadlines_mem_NP :
    schedulingWithIndividualDeadlinesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_list cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_list dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun i S h => ?_) _ exists_certificate
  · unfold schedulingWithIndividualDeadlinesDec
    cases bitDecode (α := SchedulingWithIndividualDeadlinesInstance) x <;> simp
  · obtain ⟨hw, hS⟩ := check_iff.1 (of_decide_eq_true h)
    exact ⟨hw, _, hS⟩

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
