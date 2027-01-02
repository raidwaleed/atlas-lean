/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP

A certificate lists a starting time `s(t)` for each task `t` in order. The check asks that the
instance is well formed, that each task starts inside one of its permissible intervals and ends
inside the same one, and that at most `m` tasks run at each listed starting time. Checking the
starting times suffices: a task running at a time `u` starts no later than the latest start `s(j)`
of a task running at `u` and ends after `u ≥ s(j)`, so it is running at `s(j)`, and no more tasks
run at `u` than at `s(j)` (`card_le_of_starts`). The check only adds and compares numbers; it never
runs through the times of an interval.

* `check_ofFn`: the check accepts the list of the starting times `s` exactly when the instance is
  well formed and `s` is feasible for it.
* `complete`: a well-formed feasible instance whose canonical encoding has length `n` has an
  accepted certificate of encoded length at most `n (2 n + 1)`.
* `multipleChoiceSchedulingWithinIntervals_mem_NP`: MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- At most as many tasks run at any time `u` as at the latest start of a task running at `u`.
private theorem card_le_of_starts {n l m : ℕ} (s : Fin n → ℕ)
    (h : ∀ j, (Finset.univ.filter fun t => s t ≤ s j ∧ s j < s t + l).card ≤ m) (u : ℕ) :
    (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).card ≤ m := by
  rcases (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).eq_empty_or_nonempty with hR | hR
  · rw [hR]
    exact Nat.zero_le _
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ s hR
    refine le_trans (Finset.card_le_card fun t ht => ?_) (h j)
    have hjt := hmax t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ht ⊢
    omega

-- The check on an instance `(m, l, C)` and a list `S` of starting times: every permissible interval
-- has length at least `l`, `S` has one entry for each task, each task runs inside one of its
-- permissible intervals, and at most `m` tasks run at each time in `S`.
private def check (z : MultipleChoiceSchedulingWithinIntervalsInstance × List ℕ) : Bool :=
  (z.1.2.2.all fun C => C.all fun I => decide (I.1 + z.1.2.1 ≤ I.2)) &&
  decide (z.2.length = z.1.2.2.length) &&
  ((List.range z.1.2.2.length).all fun t => (z.1.2.2.getD t []).any fun I =>
    decide (I.1 ≤ z.2.getD t 0) && decide (z.2.getD t 0 + z.1.2.1 ≤ I.2)) &&
  z.2.all fun u => decide ((z.2.filter fun s => decide (s ≤ u) && decide (u < s + z.1.2.1)).length ≤
    z.1.1)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

-- The list of the starting times `s` passes the check exactly when the instance is well formed and
-- `s` is feasible for it.
private theorem check_ofFn (i : MultipleChoiceSchedulingWithinIntervalsInstance)
    (s : Fin i.2.2.length → ℕ) : check (i, List.ofFn s) = true ↔ WellFormed i ∧
      (∀ u : ℕ, (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + i.2.1).card ≤ i.1) ∧
        ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2 := by
  have hcard (u : ℕ) : ((List.ofFn s).filter fun a =>
      decide (a ≤ u) && decide (u < a + i.2.1)).length =
        (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + i.2.1).card := by
    simp only [← Bool.decide_and, List.ofFn_eq_map, List.filter_map, List.length_map]
    rfl
  have hplace : (∀ t < i.2.2.length, ∃ I ∈ i.2.2.getD t [],
      I.1 ≤ (List.ofFn s).getD t 0 ∧ (List.ofFn s).getD t 0 + i.2.1 ≤ I.2) ↔
        ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2 := by
    rw [Fin.forall_iff]
    refine forall₂_congr fun t ht => ?_
    simp [ht]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, List.length_ofFn, hcard, hplace, List.forall_mem_ofFn_iff]
  exact ⟨fun ⟨⟨⟨hw, _⟩, hp⟩, hc⟩ => ⟨hw, card_le_of_starts s hc, hp⟩,
    fun ⟨hw, hc, hp⟩ => ⟨⟨⟨hw, trivial⟩, hp⟩, fun j => hc (s j)⟩⟩

private theorem sound (i : MultipleChoiceSchedulingWithinIntervalsInstance) (S : List ℕ)
    (h : check (i, S) = true) :
    WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i := by
  have hl : S.length = i.2.2.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  obtain ⟨s, rfl⟩ : ∃ s : Fin i.2.2.length → ℕ, S = List.ofFn s :=
    ⟨fun t => S[t], List.ext_getElem (by simp [hl]) (by simp)⟩
  exact ((check_ofFn i s).mp h).imp_right fun h => ⟨s, h⟩

-- A well-formed feasible instance has an accepted certificate of quadratic encoded length: the
-- list of feasible starting times.
private theorem complete (i : MultipleChoiceSchedulingWithinIntervalsInstance)
    (h : WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i) :
    ∃ S, check (i, S) = true ∧ (bitEncode S).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, s, hc, hp⟩ := h
  refine ⟨List.ofFn s, (check_ofFn i s).mpr ⟨hw, hc, hp⟩, ?_⟩
  have hi := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hn := (PolyRaw.length_le_encode_list i.2.2).trans hi
  have hS : ∀ a ∈ List.ofFn s, (bitEncode a).length ≤ (bitEncode i).length := by
    refine (List.forall_mem_ofFn_iff ..).mpr fun t => ?_
    obtain ⟨I, hI, -, hs⟩ := hp t
    exact (PolyRaw.length_encode_nat_mono (Nat.le_of_add_right_le hs)).trans <|
      (PolyRaw.length_encode_snd_le I).trans <| (PolyRaw.length_encode_mem_le hI).trans <|
        (PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans hi
  simpa using (PolyRaw.length_encode_list_le _ _ hS).trans
    (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn))

/-- **MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleChoiceSchedulingWithinIntervals_mem_NP :
    multipleChoiceSchedulingWithinIntervalsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn)))))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check sound _ complete
  unfold multipleChoiceSchedulingWithinIntervalsDec
  cases bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
