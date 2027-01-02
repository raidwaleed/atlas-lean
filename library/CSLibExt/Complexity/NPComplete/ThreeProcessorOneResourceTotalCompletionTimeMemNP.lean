/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three processors, one resource and a bound on total completion time

A certificate lists the completion times of the tasks in input order. To check the two capacity
constraints it suffices to visit the completion time of each task: all tasks have length one, and
unoccupied slots have zero load. This avoids a loop up to a binary time bound.

By `check_iff`, the completion times of a schedule pass the check exactly when the instance is well
formed and the schedule respects the capacities and the bound `K` on the total completion time. By
`sound`, an instance with any list that passes the check is well formed and has such a schedule.
If the total completion time is at most `K`, then so is each completion time, and the encoding of
their list has length at most `ℓ (2 ℓ + 1)`, where `ℓ` is the length of the canonical encoding of
the instance (`certificate_size`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

open ResourceConstrainedScheduling
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private abbrev Inst := ResourceConstrainedSchedulingInstance

/-! ### The check on completion times -/

-- The sum of `w row` over the requirement rows of the tasks whose completion time in `cs` is `c`.
private def load (i : Inst) (cs : List ℕ) (w : List ℕ → ℕ) (c : ℕ) : ℕ :=
  ((cs.zip i.2.2.2.1).map fun p => if p.1 = c then w p.2 else 0).sum

-- The instance is well formed, `cs` gives one completion time per task with total at most `K`, each
-- of these times is positive, and the tasks that end then number at most three and need at most the
-- resource bound in total.
private def check (i : Inst) (cs : List ℕ) : Bool :=
  decide (i.1 = 3) && decide (i.2.1 = 1) && decide (i.2.2.1.length = 1) &&
    decide (0 < bound i 0) && decide (0 < i.2.2.2.2) &&
    i.2.2.2.1.all (fun row => decide (row.length = 1) && decide (row.getD 0 0 ≤ bound i 0)) &&
    decide (cs.length = i.2.2.2.1.length) && decide (cs.sum ≤ i.2.2.2.2) &&
    cs.all fun c => decide (0 < c) && decide (load i cs (fun _ => 1) c ≤ 3) &&
      decide (load i cs (fun row => row.getD 0 0) c ≤ bound i 0)

private theorem polyCheck : PolyRaw fun z : Inst × List ℕ => check z.1 z.2 := by
  simp only [check, load, bound]
  fun_prop

-- The completion times of the schedule `σ`, in input order.
private def times (i : Inst) (σ : Task i → ℕ) : List ℕ := List.ofFn fun t => σ t + 1

private theorem load_times (i : Inst) (σ : Task i → ℕ) (w : List ℕ → ℕ) (u : ℕ) :
    load i (times i σ) w (u + 1) = ∑ t ∈ running i σ u, w (i.2.2.2.1.getD t []) := by
  have h : (times i σ).zip i.2.2.2.1 = List.ofFn fun t => (σ t + 1, i.2.2.2.1.getD t []) :=
    List.ext_getElem (by simp [times]) (by simp [times])
  rw [load, h, List.map_ofFn, List.sum_ofFn, running, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, show σ t + 1 = u + 1 ↔ σ t ≤ u ∧ u < σ t + 1 by omega]

-- A bound on the load at every completion time is a bound at every time.
private theorem load_le_iff (i : Inst) (σ : Task i → ℕ) (w : List ℕ → ℕ) (b : ℕ) :
    (∀ c ∈ times i σ, load i (times i σ) w c ≤ b) ↔
      ∀ u, ∑ t ∈ running i σ u, w (i.2.2.2.1.getD t []) ≤ b := by
  simp only [← load_times]
  refine ⟨fun h u => ?_, fun h c hc => ?_⟩
  · by_cases hu : u + 1 ∈ times i σ
    · exact h _ hu
    · rw [load_times, Finset.sum_eq_zero fun t ht => ?_]
      · exact Nat.zero_le b
      · have := (Finset.mem_filter.mp ht).2
        exact absurd (List.mem_ofFn.mpr ⟨t, by omega⟩) hu
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hc
    exact h (σ t)

private theorem wellFormed_iff (i : Inst) : ThreeProcessorOneResourceScheduling.WellFormed i ↔
    i.1 = 3 ∧ i.2.1 = 1 ∧ i.2.2.1.length = 1 ∧ 0 < bound i 0 ∧ 0 < i.2.2.2.2 ∧
      ∀ row ∈ i.2.2.2.1, row.length = 1 ∧ row.getD 0 0 ≤ bound i 0 := by
  obtain ⟨m, r, B, R, K⟩ := i
  constructor
  · rintro ⟨⟨-, -, hl, hb, hR, hK⟩, rfl, rfl⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨rfl, rfl, rfl, hb b (by simp), hK, fun row h => ⟨(hR row h).1, (hR row h).2 0 one_pos⟩⟩
  · rintro ⟨rfl, rfl, hl, hb, hK, hR⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨⟨three_pos, one_pos, rfl, by simpa [bound] using hb, fun row h => ⟨(hR row h).1,
      fun k hk => by obtain rfl := Nat.lt_one_iff.mp hk; exact (hR row h).2⟩, hK⟩, rfl, rfl⟩

-- The completion times of `σ` pass the check exactly when the instance is well formed and `σ`
-- respects the capacities and the bound on the total completion time.
private theorem check_iff (i : Inst) (σ : Task i → ℕ) : check i (times i σ) = true ↔
    ThreeProcessorOneResourceScheduling.WellFormed i ∧ (∀ u, (running i σ u).card ≤ i.1) ∧
      (∀ u, ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k) ∧
        ∑ t, (σ t + 1) ≤ i.2.2.2.2 := by
  have h₁ := load_le_iff i σ (fun _ => 1) 3
  have h₂ := load_le_iff i σ (fun row => row.getD 0 0) (bound i 0)
  have hp : ∀ c ∈ times i σ, 0 < c := by simp [times]
  have hs : (times i σ).sum = ∑ t, (σ t + 1) := List.sum_ofFn
  have hl : (times i σ).length = i.2.2.2.1.length := List.length_ofFn
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h₁
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, forall₂_and, hs, hl,
    wellFormed_iff, h₁, h₂, and_assoc, true_and]
  constructor
  · rintro ⟨hm, hr, hB, hb, hK, hl, hR, ht, -, hu, hd⟩
    refine ⟨hm, hr, hB, hb, hK, hl, hR, hm.symm ▸ hu, fun u k hk => ?_, ht⟩
    obtain rfl : k = 0 := by omega
    exact hd u
  · rintro ⟨hm, hr, hB, hb, hK, hl, hR, hu, hd, ht⟩
    exact ⟨hm, hr, hB, hb, hK, hl, hR, ht, hp, hm ▸ hu, fun u => hd u 0 (by omega)⟩

-- An instance with a list that passes the check is well formed and feasible: the list consists of
-- the completion times of a schedule.
private theorem sound {i : Inst} {cs : List ℕ} (h : check i cs = true) :
    ThreeProcessorOneResourceScheduling.WellFormed i ∧
      ThreeProcessorOneResourceTotalCompletionTimeFeasible i := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨-, hl⟩, -⟩, hc⟩ := h'
  have he : cs = times i fun t => cs[t.val]'(hl.symm ▸ t.isLt) - 1 := by
    refine List.ext_getElem (by simp [times, hl]) fun t h₁ h₂ => ?_
    have := (hc _ (List.getElem_mem h₁)).1.1
    simp only [times, List.getElem_ofFn]
    omega
  rw [he, check_iff] at h
  exact ⟨h.1, _, h.2⟩

/-! ### Length of the witness -/

private theorem certificate_size {i : Inst} {σ : Task i → ℕ}
    (h : ∑ t, (σ t + 1) ≤ i.2.2.2.2) :
    (bitEncode (times i σ)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hn := PolyRaw.length_le_encode_list i.2.2.2.1
  have hi : (bitEncode i).length = 2 * i.1.size + 1 + (2 * i.2.1.size + 1 +
      (2 * (bitEncode i.2.2.1).length + 1 + (2 * (bitEncode i.2.2.2.1).length + 1 +
        i.2.2.2.2.size))) := by
    simp [PolyRaw.encode_prod]
  refine (list_nat_encode_length_le _ i.2.2.2.2.size fun c hc => Nat.size_le_size ?_).trans
    (Nat.mul_le_mul (by simp [times]; omega) (by omega))
  exact (List.le_sum_of_mem hc).trans (List.sum_ofFn.trans_le h)

/-- **RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP for one
resource and three processors.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem threeProcessorOneResourceTotalCompletionTime_mem_NP :
    threeProcessorOneResourceTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyCanonical_nat
  have n' := polyDecodable_nat
  have l := polyCanonical_list n
  have l' := polyDecodable_list n'
  refine mem_NP_of_polyRaw
    (polyCanonical_prod n (polyCanonical_prod n
      (polyCanonical_prod l (polyCanonical_prod (polyCanonical_list l) n))))
    (polyDecodable_prod n' (polyDecodable_prod n'
      (polyDecodable_prod l' (polyDecodable_prod (polyDecodable_list l') n')))) l l'
    (P := fun i => ThreeProcessorOneResourceScheduling.WellFormed i ∧
      ThreeProcessorOneResourceTotalCompletionTimeFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold threeProcessorOneResourceTotalCompletionTimeDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hw, σ, h⟩
    exact ⟨times i σ, (check_iff i σ).2 ⟨hw, h⟩, by simpa using certificate_size h.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
