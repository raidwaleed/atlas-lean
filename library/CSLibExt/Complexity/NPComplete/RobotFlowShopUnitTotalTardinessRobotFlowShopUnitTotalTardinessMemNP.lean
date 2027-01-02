/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Total tardiness in a unit flow shop with a single robot

`robotFlowShopUnitTotalTardiness_mem_NP` proves membership in NP. The certificate lists, for each
job in order, its transport time and due date, its start times on the two machines and the start
time of its transport. The verifier compares the listed data with the instance and checks the
schedule and its total tardiness. In a schedule of total tardiness at most the budget `K`, a job
with due date `d` completes by time `d + K`, so a yes-instance has an accepted certificate of
encoded length at most quadratic in that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

section Helpers

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := RobotFlowShopUnitTotalTardinessInstance

-- A row `((t, d), a, b, r)` stores the transport time and due date of a job, its start times
-- on the two machines and the start time of its transport.
private abbrev Row := (ℕ × ℕ) × ℕ × ℕ × ℕ

private def timely (s : Row) : Bool :=
  decide (s.2.1 < s.2.2.2) && decide (s.2.2.2 + s.1.1 ≤ s.2.2.1)

private def apart (s t : Row) : Bool :=
  !decide (s.2.1 = t.2.1) && !decide (s.2.2.1 = t.2.2.1) &&
    (decide (s.2.2.2 + s.1.1 ≤ t.2.2.2) || decide (t.2.2.2 + t.1.1 ≤ s.2.2.2))

private def check (z : Inst × List Row) : Bool :=
  decide (z.2.map (fun s => s.1) = z.1.1) && z.2.all timely &&
    decide (z.2.Pairwise fun s t => apart s t = true) &&
    decide ((z.2.map fun s => s.2.2.1 + 1 - s.1.2).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  have hp : PolyRaw fun z : Inst × List Row =>
      decide (z.2.Pairwise fun s t => apart s t = true) :=
    PolyRaw.listPairwise (R := fun _ => apart) (by fun_prop) (by unfold apart; fun_prop)
  unfold check timely
  fun_prop

private theorem sound (i : Inst) (l : List Row) (h : check (i, l) = true) :
    RobotFlowShopUnitTotalTardinessFeasible i := by
  obtain ⟨ps, k⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨rfl, ht⟩, ha⟩, hs⟩ := h
  let f (j : Job (l.map fun s => s.1, k)) : Row := l[j.val]'(by simpa using j.isLt)
  have hf (j) : (l.map fun s => s.1).get j = (f j).1 := by simp [f]
  have hv (j) := ht (f j) (List.getElem_mem _)
  have hd (j m) (hne : j ≠ m) : apart (f j) (f m) = true ∨ apart (f m) (f j) = true := by
    rw [List.pairwise_iff_getElem] at ha
    exact (lt_or_gt_of_ne hne).imp (ha _ _ _ _) (ha _ _ _ _)
  simp only [apart, timely, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hv hd
  refine ⟨fun m j => if m = 0 then (f j).2.1 else (f j).2.2.1, fun j => (f j).2.2.2,
    ⟨⟨fun m => ⟨fun j n heq => ?_, fun _ _ hlt => hlt⟩, fun j => ?_⟩, fun j => ?_,
      fun j n hne => ?_⟩, ?_⟩
  · by_contra hne
    have := hd j n hne
    fin_cases m <;> simp at heq <;> omega
  · have := hv j
    simp only [transportTime, hf, one_ne_zero, ↓reduceIte]
    omega
  · have := hv j
    simp only [transportTime, hf, one_ne_zero, ↓reduceIte]
    omega
  · have := hd j n hne
    simp only [transportTime, hf]
    omega
  · refine le_of_eq_of_le ?_ hs
    rw [← Fin.sum_univ_getElem]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
    simp [dueDate, f]

private theorem complete (i : Inst) (h : RobotFlowShopUnitTotalTardinessFeasible i) :
    ∃ l, check (i, l) = true ∧
      (bitEncode l).length ≤ (bitEncode i).length * (10 * (bitEncode i).length + 7) := by
  obtain ⟨σ, ρ, ⟨⟨hm, _⟩, ht, hr⟩, hs⟩ := h
  refine ⟨List.ofFn fun j => (i.1.get j, σ 0 j, σ 1 j, ρ j), ?_, ?_⟩
  · simp only [check, apart, timely, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_ofFn,
      List.map_ofFn, List.sum_ofFn, List.pairwise_ofFn]
    refine ⟨⟨⟨List.ofFn_get _, ?_⟩, fun j k hjk => ?_⟩, hs⟩
    · rintro _ ⟨j, rfl⟩
      exact ht j
    · exact ⟨⟨(hm 0).1.ne hjk.ne, (hm 1).1.ne hjk.ne⟩, hr j k hjk.ne⟩
  · have hi := PolyRaw.length_encode_prod i
    refine (PolyRaw.length_encode_list_le _ (5 * (bitEncode i).length + 3) ?_).trans ?_
    · intro s hs'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs'
      have hj := PolyRaw.length_encode_mem_le (List.get_mem i.1 j)
      have hd := PolyRaw.length_encode_prod (i.1.get j)
      have hk := (Finset.single_le_sum (f := fun j => σ 1 j + 1 - dueDate i j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hs
      have hb := PolyRaw.length_encode_add_le (i.1.get j).2 i.2
      have := ht j
      simp only [dueDate] at hk
      have h₀ := PolyRaw.length_encode_nat_mono (show σ 0 j ≤ (i.1.get j).2 + i.2 by omega)
      have h₁ := PolyRaw.length_encode_nat_mono (show σ 1 j ≤ (i.1.get j).2 + i.2 by omega)
      have h₂ := PolyRaw.length_encode_nat_mono (show ρ j ≤ (i.1.get j).2 + i.2 by omega)
      simp only [PolyRaw.length_encode_prod (_, _)]
      omega
    · rw [List.length_ofFn]
      have := PolyRaw.length_le_encode_list i.1
      exact Nat.mul_le_mul (by omega) (by omega)

end Helpers

open Polynomial BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop in
/-- **F2;R1|p_ij=1;t_i|ΣT_i belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem robotFlowShopUnitTotalTardiness_mem_NP :
    robotFlowShopUnitTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list cp) cn)
    (polyDecodable_prod (polyDecodable_list dp) dn)
    (polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cn cp)))
    (polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dn dp)))
    (P := RobotFlowShopUnitTotalTardinessFeasible) (fun x => ?_) polyCheck sound
    (X * (10 * X + 7)) fun i h => by simpa using complete i h
  cases h : bitDecode (α := Inst) x <;>
    simp [robotFlowShopUnitTotalTardinessDec, h, show ∀ i, WellFormed i from fun _ => trivial]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
