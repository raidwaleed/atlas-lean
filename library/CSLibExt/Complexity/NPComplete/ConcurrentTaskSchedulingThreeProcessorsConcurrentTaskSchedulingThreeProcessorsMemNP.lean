/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Concurrent task scheduling on three processors belongs to NP

The verifier checks well-formedness and reads binary start times from a list indexed by task.
It checks the deadline, precedence and the sum of degrees at each task's start time. Since
all tasks take one time step, any time with a running task is one of these start times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors

open MetaMathlibExt BitstringEncoding
open ResourceConstrainedScheduling (Task req running bound)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed PrecedenceFeasible Prec)

open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)

private abbrev Input := PrecedenceResourceSchedulingInstance

private def valid (x : Input) : Bool :=
  let tasks := List.range x.1.2.2.2.1.length
  decide ((x.1.1 = 3 ∧ x.1.2.1 = 1 ∧ x.1.2.2.1.length = 1 ∧ bound x.1 0 = 3 ∧
    0 < x.1.2.2.2.2 ∧ ∀ row ∈ x.1.2.2.2.1, row.length = 1 ∧
      (row.getD 0 0 = 1 ∨ row.getD 0 0 = 2)) ∧
    (∀ p ∈ x.2, p.1 < x.1.2.2.2.1.length ∧ p.2 < x.1.2.2.2.1.length) ∧
    (∀ i ∈ tasks, (i, i) ∉ x.2) ∧
    ∀ i ∈ tasks, ∀ j ∈ tasks, ∀ k ∈ tasks,
      (i, j) ∈ x.2 → (j, k) ∈ x.2 → (i, k) ∈ x.2)

private theorem wf_iff (x : Input) : valid x = true ↔ WellFormed x := by
  simp only [valid, decide_eq_true_eq, List.mem_range, Nat.forall_lt_iff_fin]
  unfold WellFormed PrecedenceWellFormed ResourceConstrainedScheduling.WellFormed bound req
  constructor
  · rintro ⟨⟨hm, hr, hl, hb, hd, rows⟩, pairs, irr, tr⟩
    refine ⟨⟨⟨by omega, by omega, by omega, ?_, ?_, hd⟩, pairs,
      { irrefl := irr, trans := tr }⟩, hm, hr, hb, ?_⟩
    · intro b hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi0 : i = 0 := by omega
      subst i
      rw [List.getD_eq_getElem _ _ hi] at hb
      omega
    · intro row hrow
      obtain ⟨hlen, hdeg⟩ := rows row hrow
      refine ⟨by omega, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      omega
    · intro t
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact (rows _ (List.getElem_mem _)).2
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ord⟩, hm, hr, hb, deg⟩
    refine ⟨⟨hm, hr, hl.trans hr, hb, hd, fun row hrow => ?_⟩, pairs, ord.irrefl, ord.trans⟩
    refine ⟨(rows row hrow).1.trans hr, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    simpa only [List.getD_eq_getElem _ _ hi] using deg ⟨i, hi⟩

private def schedule (x : Input) (z : List ℕ) : Bool :=
  let tasks := List.range x.1.2.2.2.1.length
  decide (∀ i ∈ tasks, z.getD i 0 < x.1.2.2.2.2 ∧
    (∀ j ∈ tasks, (i, j) ∈ x.2 → z.getD i 0 < z.getD j 0) ∧
    (tasks.map fun j => if z.getD j 0 = z.getD i 0 then
      (x.1.2.2.2.1.getD j []).getD 0 0 else 0).sum ≤ 3)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun e : Input × List ℕ => valid e.1 && schedule e.1 e.2) := by
  simp only [valid, schedule, Bool.decide_and, Bool.decide_or, List.decide_forall_mem,
    decide_not, decide_implies, dite_eq_ite]
  unfold bound
  fun_prop

private theorem schedule_iff {x : Input} (hw : WellFormed x) (z : List ℕ) (σ : Task x.1 → ℕ)
    (hz : ∀ i, z.getD i.val 0 = σ i) :
    schedule x z = true ↔ (∀ t, σ t + 1 ≤ x.1.2.2.2.2) ∧
      (∀ a, (running x.1 σ a).card ≤ x.1.1) ∧
      (∀ i j, Prec x i j → σ i + 1 ≤ σ j) ∧
      ∀ a, ∀ k < x.1.2.1, ∑ t ∈ running x.1 σ a, req x.1 t k ≤ bound x.1 k := by
  obtain ⟨-, hm, hr, hb, hd⟩ := hw
  have cap (i : Task x.1) :
      ((List.range x.1.2.2.2.1.length).map fun j => if z.getD j 0 = z.getD i.val 0 then
        (x.1.2.2.2.1.getD j []).getD 0 0 else 0).sum =
        ∑ j ∈ running x.1 σ (σ i), req x.1 j 0 := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range,
      running, Finset.sum_filter]
    simp only [hz, req, Nat.lt_succ_iff, ← Nat.le_antisymm_iff]
  conv_lhs => simp only [schedule, decide_eq_true_eq, List.mem_range, Nat.forall_lt_iff_fin, cap]
  simp only [hz]
  constructor
  · intro h
    have load (a : ℕ) : ∑ t ∈ running x.1 σ a, req x.1 t 0 ≤ 3 := by
      rcases (running x.1 σ a).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · simp [he]
      · obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hi).2
        have ha : a = σ i := by omega
        rw [ha]
        exact (h i).2.2
    refine ⟨fun i => (h i).1, fun a => ?_, fun i j hij => (h i).2.1 j hij, fun a k hk => ?_⟩
    · rw [hm]
      calc
        _ = ∑ _t ∈ running x.1 σ a, (1 : ℕ) := by simp
        _ ≤ ∑ t ∈ running x.1 σ a, req x.1 t 0 := by
          exact Finset.sum_le_sum fun t _ => by have := hd t; omega
        _ ≤ 3 := load a
    · have : k = 0 := by omega
      rw [this, hb]
      exact load a
  · rintro ⟨dl, -, pr, res⟩ i
    refine ⟨dl i, pr i, ?_⟩
    rw [← hb]
    exact res _ _ (by omega)

private theorem cert_length_le {i : Input} (σ : Task i.1 → ℕ) (hk : ∀ j, σ j + 1 ≤ i.1.2.2.2.2) :
    (bitEncode (List.ofFn σ)).length ≤ (bitEncode i).length ^ 2 := by
  refine (list_nat_encode_length_le _ i.1.2.2.2.2.size fun a ha => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le_size (Nat.le_of_succ_le (hk j))
  · have := PolyRaw.length_le_encode_list i.1.2.2.2.1
    rw [List.length_ofFn, pow_two]
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **CONCURRENT TASK SCHEDULING ON THREE PROCESSORS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem concurrentTaskSchedulingThreeProcessors_mem_NP :
    concurrentTaskSchedulingThreeProcessorsDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have ci : PolyCanonical Input := polyCanonical_prod (polyCanonical_prod cn
    (polyCanonical_prod cn (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cl) cn))))
    (polyCanonical_list (polyCanonical_prod cn cn))
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list hl
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod ht hn))))
    (polyDecodable_list (polyDecodable_prod hn hn))
  refine mem_NP_of_polyRaw ci hi cl hl (P := fun i => WellFormed i ∧ PrecedenceFeasible i)
    (fun x => ?_) polyCheck ?_ (Polynomial.X ^ 2) ?_
  · cases hx : bitDecode (α := Input) x <;> simp [concurrentTaskSchedulingThreeProcessorsDec, hx]
  · intro i z hz
    obtain ⟨hv, hs⟩ := Bool.and_eq_true _ _ |>.mp hz
    have h := (wf_iff i).mp hv
    exact ⟨h, fun j => z.getD j.val 0, (schedule_iff h z _ (fun _ => rfl)).mp hs⟩
  · rintro i ⟨hv, σ, dl, card, pr, res⟩
    refine ⟨List.ofFn σ, Bool.and_eq_true _ _ |>.mpr ⟨(wf_iff i).mpr hv,
      (schedule_iff hv _ σ ?_).mpr ⟨dl, card, pr, res⟩⟩, ?_⟩
    · intro j
      simp
    · simpa using cert_length_le σ dl

end MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
