/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UET-UCT scheduling with unrestricted processors and makespan at most six belongs to NP

The witness lists the job indices, start times and processors in job order. The verifier
compares the indices with the range determined by the processing times, then checks all jobs,
pairs of jobs and precedence arcs. Missing table entries default to zero and must still pass
all scheduling constraints. In an accepted schedule the start time strictly increases along
every arc, ruling out cycles. No loop enumerates the processors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open MetaMathlibExt BitstringEncoding
open UetUctScheduling (UetUctSchedulingInstance UetUctSchedulingFeasible Arc)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ × List ℕ

private def check (z : UetUctSchedulingInstance × Certificate) : Bool :=
  let i := z.1
  let ids := z.2.1
  let start (j : ℕ) := z.2.2.1.getD j 0
  let machine (j : ℕ) := z.2.2.2.getD j 0
  decide (0 < i.1) && decide (i.2.1.length ≤ i.1) && decide (i.2.2.2 = 6) &&
    i.2.1.all (fun p => decide (p = 1)) && decide (ids = List.range i.2.1.length) &&
    ids.all (fun j => decide (start j < 6) && decide (machine j < i.1)) &&
    ids.all (fun j => ids.all fun k =>
      decide (j = k) || !decide (machine j = machine k) || !decide (start j = start k)) &&
    i.2.2.1.all fun a =>
      decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length) &&
      decide (start a.1 < start a.2) &&
      (decide (machine a.1 = machine a.2) || decide (start a.1 + 1 + 1 ≤ start a.2))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check
  dsimp only
  fun_prop

private theorem sound (i : UetUctSchedulingInstance) (w : Certificate) (h : check (i, w) = true) :
    WellFormed i ∧ UetUctSchedulingFeasible i := by
  obtain ⟨ids, times, processors⟩ := w
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, and_assoc, or_assoc] at h
  obtain ⟨hm, hn, hd, hu, rfl, hb, hc, ha⟩ := h
  simp only [List.mem_range] at hb hc
  let S (j : Fin i.2.1.length) := times.getD j 0
  let P (j : Fin i.2.1.length) : Fin i.1 := ⟨processors.getD j 0, (hb j j.isLt).2⟩
  have step (j k) (hjk : Arc i j k) : S j < S k ∧ (P j = P k ∨ S j + 1 + 1 ≤ S k) := by
    have hh := (ha (j.val, k.val) hjk).2.2
    exact ⟨hh.1, hh.2.imp_left Fin.ext⟩
  have inc (j k) (hjk : Relation.TransGen (Arc i) j k) : S j < S k := by
    induction hjk with
    | single h => exact (step _ _ h).1
    | tail _ h ih => exact ih.trans (step _ _ h).1
  refine ⟨⟨⟨hm, hu, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
    fun j h => lt_irrefl _ (inc j j h)⟩, hn, hd⟩, S, P, ?_,
    fun j k h _ => (step j k h).1, fun j k h hp => (step j k h).2.resolve_left hp, ?_⟩
  · intro j k hne hp
    have hh := hc j j.isLt k k.isLt
    exact (hh.resolve_left (fun e => hne (Fin.ext e))).resolve_left
      (not_not.mpr (congrArg Fin.val hp))
  · intro j
    rw [hd]
    exact (hb j j.isLt).1

private def certificate {n m : ℕ} (S : Fin n → ℕ) (P : Fin n → Fin m) : Certificate :=
  (List.range n, List.ofFn S, List.ofFn fun j => (P j).val)

private theorem complete {i : UetUctSchedulingInstance} (h : WellFormed i)
    {S : Fin i.2.1.length → ℕ} {P : Fin i.2.1.length → Fin i.1}
    (hc : ∀ j k, j ≠ k → P j = P k → S j ≠ S k)
    (hs : ∀ j k, Arc i j k → P j = P k → S j + 1 ≤ S k)
    (hd : ∀ j k, Arc i j k → P j ≠ P k → S j + 1 + 1 ≤ S k)
    (ht : ∀ j, S j + 1 ≤ i.2.2.2) : check (i, certificate S P) = true := by
  obtain ⟨⟨hm, hu, ha, -⟩, hn, he⟩ := h
  rw [he] at ht
  simp only [check, certificate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc, or_assoc, true_and]
  refine ⟨hm, hn, he, hu, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
    exact ⟨ht _, (P _).isLt⟩
  · intro j hj k hk
    simp only [List.getD, List.getElem?_ofFn, hj, hk, ↓reduceDIte, Option.getD_some,
      decide_eq_false_iff_not]
    by_cases h : j = k
    · exact Or.inl h
    by_cases hp : P ⟨j, hj⟩ = P ⟨k, hk⟩
    · exact Or.inr (Or.inr (hc _ _ (fun e => h (congrArg Fin.val e)) hp))
    · exact Or.inr (Or.inl (fun e => hp (Fin.ext e)))
  · intro a h
    obtain ⟨hj, hk⟩ := ha a h
    let j : Fin i.2.1.length := ⟨a.1, hj⟩
    let k : Fin i.2.1.length := ⟨a.2, hk⟩
    refine ⟨hj, hk, ?_⟩
    simp only [List.getD, List.getElem?_ofFn, hj, hk, ↓reduceDIte, Option.getD_some,
      decide_eq_true_eq]
    by_cases hp : P j = P k
    · exact ⟨hs j k h hp, Or.inl (congrArg Fin.val hp)⟩
    · have hh := hd j k h hp
      exact ⟨Nat.le_of_succ_le hh, Or.inr hh⟩

open PolyRaw in
private theorem length_certificate {i : UetUctSchedulingInstance} (hn : i.2.1.length ≤ i.1)
    (S : Fin i.2.1.length → ℕ) (P : Fin i.2.1.length → Fin i.1)
    (ht : ∀ j, S j + 1 ≤ i.2.2.2) :
    (bitEncode (certificate S P)).length ≤
      5 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 2 := by
  let N := (bitEncode i).length
  have hj : i.2.1.length ≤ N := (length_le_encode_list i.2.1).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))
  have hm := length_encode_fst_le i
  have hd := (length_encode_snd_le i.2.2).trans
    ((length_encode_snd_le i.2).trans (length_encode_snd_le i))
  have hi := length_encode_list_le (List.range i.2.1.length) N fun _ h =>
    (length_encode_nat_mono ((List.mem_range.mp h).le.trans hn)).trans hm
  have hs := length_encode_list_le (List.ofFn S) N (by
    intro s h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact (length_encode_nat_mono (Nat.le_of_succ_le (ht j))).trans hd)
  have hp := length_encode_list_le (List.ofFn fun j => (P j).val) N (by
    intro p h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact (length_encode_nat_mono (P j).isLt.le).trans hm)
  rw [List.length_range] at hi
  rw [List.length_ofFn] at hs hp
  change _ ≤ 5 * (N * (2 * N + 1)) + 2
  simp only [certificate, length_encode_prod]
  have := Nat.mul_le_mul_right (2 * N + 1) hj
  omega

/-- **UET-UCT SCHEDULING ON UNBOUNDEDLY MANY PROCESSORS WITH MAKESPAN AT MOST 6 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem uetUctUnboundedMakespanSix_mem_NP :
    uetUctUnboundedMakespanSixDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cl
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod dl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_prod cl (polyCanonical_prod cl cl))
    (polyDecodable_prod dl (polyDecodable_prod dl dl))
    (P := fun i => WellFormed i ∧ UetUctSchedulingFeasible i) ?_ polyCheck sound
    (5 * (Polynomial.X * (2 * Polynomial.X + 1)) + 2) ?_
  · intro x
    cases hx : bitDecode (α := UetUctSchedulingInstance) x <;>
      simp [uetUctUnboundedMakespanSixDec, hx]
  · rintro i ⟨hw, S, P, hc, hs, hd, ht⟩
    refine ⟨certificate S P, complete hw hc hs hd ht, ?_⟩
    simpa using length_certificate hw.2.1 S P ht

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
