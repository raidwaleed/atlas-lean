/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FinCases

/-!
# F2;R1|p_ij=1;t_i;r_i|L_max belongs to NP

* `robotFlowShopUnitReleaseLateness_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Helpers

private abbrev Instance := RobotFlowShopUnitReleaseLatenessInstance
private abbrev JobData := ℕ × ℕ × ℕ
private abbrev Bound := ℕ × ℕ

/-- A row records the job index, the first operation's start, the transport's
start and end, and the second operation's start. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev rowIndex (s : Row) := s.1
private abbrev firstStart (s : Row) := s.2.1
private abbrev robotStart (s : Row) := s.2.2.1
private abbrev robotEnd (s : Row) := s.2.2.2.1
private abbrev secondStart (s : Row) := s.2.2.2.2

private def jobOk (bound : Bound) (a : JobData) (s : Row) : Bool :=
  decide (a.1 ≤ firstStart s) &&
    (decide (firstStart s + 1 ≤ robotStart s) &&
      (decide (robotStart s + a.2.1 = robotEnd s) &&
        (decide (robotEnd s ≤ secondStart s) &&
          decide (secondStart s + 1 + bound.2 ≤ a.2.2 + bound.1))))

private def pairOk (s t : Row) : Bool :=
  decide (rowIndex s = rowIndex t) ||
    (!decide (firstStart s = firstStart t) &&
      (!decide (secondStart s = secondStart t) &&
        (decide (robotEnd s ≤ robotStart t) || decide (robotEnd t ≤ robotStart s))))

-- Matching the indices to the full range ensures that `zip` checks exactly one row per job.
private def check (i : Instance) (ss : List Row) : Bool :=
  !i.1.isEmpty &&
    (decide (ss.map rowIndex = List.range i.1.length) &&
      ((i.1.zip ss).all (fun p => jobOk i.2 p.1 p.2) && ss.all (fun s => ss.all (pairOk s))))

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck : PolyRaw (fun z : Instance × List Row => check z.1 z.2) := by
  unfold check jobOk pairOk rowIndex firstStart robotStart robotEnd secondStart
  fun_prop

private theorem schedule_of_check (i : Instance) (ss : List Row) (hc : check i ss = true) :
    WellFormed i ∧ RobotFlowShopUnitReleaseLatenessFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hf, hi, hj, hp⟩ := hc
  have hl : i.1.length = ss.length := by simpa using (congrArg List.length hi).symm
  let row (j : Job i) : Row := getElem ss j.val (hl ▸ j.isLt)
  let σ (m : Fin 2) (j : Job i) : ℕ := if m = 0 then firstStart (row j) else secondStart (row j)
  let ρ (j : Job i) : ℕ := robotStart (row j)
  have hindex (j : Job i) : rowIndex (row j) = j.val := by
    have h : j.val < (ss.map rowIndex).length := by simp [← hl]
    simpa only [List.getElem_map, List.getElem_range] using List.getElem_of_eq hi h
  have hjob (j : Job i) : jobOk i.2 i.1[j.val] (row j) = true := by
    have h : j.val < (i.1.zip ss).length := by simp [← hl]
    simpa only [List.getElem_zip] using hj _ (List.getElem_mem h)
  simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at hjob
  have hpair (j k : Job i) (hjk : j ≠ k) :
      firstStart (row j) ≠ firstStart (row k) ∧ secondStart (row j) ≠ secondStart (row k) ∧
        (robotEnd (row j) ≤ robotStart (row k) ∨ robotEnd (row k) ≤ robotStart (row j)) := by
    have he : rowIndex (row j) ≠ rowIndex (row k) := by
      rw [hindex, hindex]
      exact fun h => hjk (Fin.ext h)
    have h := hp (row j) (List.getElem_mem _) (row k) (List.getElem_mem _)
    simpa [pairOk, he] using h
  refine ⟨hf, σ, ρ, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro m
    refine ⟨fun j k e => ?_, fun j k h => ?_⟩
    · by_contra h
      obtain ⟨h₀, h₁, -⟩ := hpair j k h
      fin_cases m
      · exact h₀ e
      · exact h₁ e
    · change σ m k + 1 ≤ σ m j
      omega
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hjob j
    change firstStart (row j) + 1 + transportTime i j ≤ secondStart (row j)
    change robotStart (row j) + transportTime i j = robotEnd (row j) at h₂
    change firstStart (row j) + 1 ≤ robotStart (row j) at h₁
    change robotEnd (row j) ≤ secondStart (row j) at h₃
    omega
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hjob j
    change robotStart (row j) + transportTime i j = robotEnd (row j) at h₂
    exact ⟨h₁, h₂ ▸ h₃⟩
  · intro j k h
    obtain ⟨-, -, hj, -, -⟩ := hjob j
    obtain ⟨-, -, hk, -, -⟩ := hjob k
    change ρ j + transportTime i j = robotEnd (row j) at hj
    change ρ k + transportTime i k = robotEnd (row k) at hk
    simpa only [hj, hk] using (hpair j k h).2.2
  · intro j
    exact (hjob j).1
  · intro j
    exact (hjob j).2.2.2.2

private def scheduleRows (i : Instance) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    List Row :=
  List.ofFn fun j => (j.val, σ 0 j, ρ j, ρ j + transportTime i j, σ 1 j)

private theorem check_of_schedule {i : Instance} (hf : WellFormed i)
    {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hr : ∀ j, releaseDate i j ≤ σ 0 j)
    (hd : ∀ j, σ 1 j + 1 + i.2.2 ≤ dueDate i j + i.2.1) :
    check i (scheduleRows i σ ρ) = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨hf, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [scheduleRows])
    intro j hj hj'
    simp [scheduleRows, rowIndex]
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < i.1.length := by simpa [scheduleRows] using hj
    simp only [List.getElem_zip, scheduleRows, List.getElem_ofFn, jobOk, firstStart, robotStart,
      robotEnd, secondStart, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr ⟨j, hj'⟩, (hs.2.1 ⟨j, hj'⟩).1, rfl, (hs.2.1 ⟨j, hj'⟩).2, hd ⟨j, hj'⟩⟩
  · intro s hs' t ht'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht'
    simp only [pairOk, rowIndex, firstStart, secondStart, robotEnd, robotStart, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases h : j = k
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ⟨fun e => h ((hs.1.1 0).1 e), fun e => h ((hs.1.1 1).1 e), hs.2.2 _ _ h⟩

open PolyRaw in
private theorem certificateLength {i : Instance}
    {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hd : ∀ j, σ 1 j + 1 + i.2.2 ≤ dueDate i j + i.2.1) :
    (bitEncode (scheduleRows i σ ρ)).length ≤
      (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  have hl := (length_le_encode_list i.1).trans (length_encode_fst_le i)
  refine (length_encode_list_le _ (9 * (bitEncode i).length + 4) ?_).trans (Nat.mul_le_mul ?_ ?_)
  · intro s h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    have hj : (bitEncode j.val).length ≤ (bitEncode i).length := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((j.isLt.le.trans hl).trans_lt Nat.lt_two_pow_self)
    -- The due date and the positive part of the lateness bound occur in the input.
    have h₁ : (bitEncode (σ 1 j)).length ≤ (bitEncode i).length := by
      have hlate := hd j
      refine (length_encode_nat_mono (show σ 1 j ≤ dueDate i j + i.2.1 by omega)).trans
        ((length_encode_add_le _ _).trans ?_)
      have hmem := length_encode_mem_le (List.getElem_mem j.isLt)
      simp only [dueDate, List.get_eq_getElem, length_encode_prod] at hmem ⊢
      omega
    obtain ⟨ha, hb⟩ := hs.2.1 j
    have h₀ := length_encode_nat_mono (show σ 0 j ≤ σ 1 j by omega)
    have hρ := length_encode_nat_mono (show ρ j ≤ σ 1 j by omega)
    have hend := length_encode_nat_mono hb
    simp only [length_encode_prod] at hj h₁ ⊢
    omega
  · simpa only [scheduleRows, List.length_ofFn] using hl
  · omega

end Helpers

/-- **F2;R1|p_ij=1;t_i;r_i|L_max belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitReleaseLateness_mem_NP :
    robotFlowShopUnitReleaseLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc₂ := polyCanonical_prod hc hc
  have hd₂ := polyDecodable_prod hd hd
  have hc₃ := polyCanonical_prod hc hc₂
  have hd₃ := polyDecodable_prod hd hd₂
  refine mem_NP_of_polyRaw
    (P := fun i : Instance => WellFormed i ∧ RobotFlowShopUnitReleaseLatenessFeasible i)
    (polyCanonical_prod (polyCanonical_list hc₃) hc₂)
    (polyDecodable_prod (polyDecodable_list hd₃) hd₂)
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc₃)))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd₃)))
    ?_ polyCheck schedule_of_check (Polynomial.X * (18 * Polynomial.X + 9)) ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;> simp [robotFlowShopUnitReleaseLatenessDec, h]
  · rintro i ⟨hf, σ, ρ, hs, hr, hlate⟩
    refine ⟨scheduleRows i σ ρ, check_of_schedule hf hs hr hlate, ?_⟩
    simpa using certificateLength hs hlate

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
