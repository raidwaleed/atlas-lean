/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Membership in NP for two-machine open shop with two delay values

`twoMachineOpenShopTwoDelayValues_mem_NP` verifies a certificate listing the two
start times of every job. The verifier checks that every delay is one of the two
given values and that the listed start times satisfy the conditions of a feasible
schedule: the deadline, the order of the jobs on each machine and the delays.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance WellFormed)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

-- The certificate `z.2` lists the start times on the two machines of each job of `z.1`; a missing
-- entry counts as `(0, 0)`. The check asks that `z.1` is well formed, that every operation ends by
-- the deadline, that on each machine one of any two different jobs ends no later than the other
-- starts, and that the operations of every job, in one of the two orders, are at least the job's
-- delay apart.
private def check (z : TwoMachineFlowShopTwoDelayValuesInstance × List (ℕ × ℕ)) : Bool :=
  let p (j : ℕ) := z.1.2.2.1.getD j (0, 0, 0)
  let s (j : ℕ) := z.2.getD j (0, 0)
  let jobs := List.range z.1.2.2.1.length
  (z.1.2.2.1.all fun j => decide (j.2.2 = z.1.1) || decide (j.2.2 = z.1.2.1)) &&
    (jobs.all fun j => decide ((s j).1 + (p j).1 ≤ z.1.2.2.2) &&
      decide ((s j).2 + (p j).2.1 ≤ z.1.2.2.2)) &&
    (jobs.all fun j => jobs.all fun k => decide (j = k) ||
      (decide ((s j).1 + (p j).1 ≤ (s k).1) || decide ((s k).1 + (p k).1 ≤ (s j).1))) &&
    (jobs.all fun j => jobs.all fun k => decide (j = k) ||
      (decide ((s j).2 + (p j).2.1 ≤ (s k).2) || decide ((s k).2 + (p k).2.1 ≤ (s j).2))) &&
    jobs.all fun j => decide ((s j).1 + (p j).1 + (p j).2.2 ≤ (s j).2) ||
      decide ((s j).2 + (p j).2.1 + (p j).2.2 ≤ (s j).1)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  dsimp only
  fun_prop

private theorem check_sound {i : TwoMachineFlowShopTwoDelayValuesInstance} {c : List (ℕ × ℕ)}
    (h : check (i, c) = true) : WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hw, hK, h₁, h₂, hd⟩ := h
  exact ⟨hw, fun j => (c.getD j (0, 0)).1, fun j => (c.getD j (0, 0)).2, hK,
    fun j hj k hk => (h₁ j hj k hk).resolve_left, fun j hj k hk => (h₂ j hj k hk).resolve_left, hd⟩

-- For a well-formed instance `i` with a feasible schedule, the list of the start times of the
-- schedule passes the check, and its encoding has at most `|e(i)| (6 |e(i)| + 3)` bits, where
-- `e(i)` is the encoding of `i`.
private theorem check_complete {i : TwoMachineFlowShopTwoDelayValuesInstance} (hw : WellFormed i)
    (hf : TwoMachineOpenShopTwoDelayValuesFeasible i) : ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  obtain ⟨a, b, hK, h₁, h₂, hd⟩ := hf
  let c := (List.range i.2.2.1.length).map fun j => (a j, b j)
  have hc (j : ℕ) (hj : j < i.2.2.1.length) : c.getD j (0, 0) = (a j, b j) := by
    simp [c, hj]
  refine ⟨c, ?_, (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) ?_).trans ?_⟩
  · simp +contextual only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, and_assoc, hc]
    exact ⟨hw, hK, fun j hj k hk => or_iff_not_imp_left.2 (h₁ j hj k hk),
      fun j hj k hk => or_iff_not_imp_left.2 (h₂ j hj k hk), hd⟩
  · have hi := (PolyRaw.length_encode_snd_le i.2.2).trans <|
      (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    simp only [c, List.forall_mem_map, List.mem_range, PolyRaw.length_encode_prod]
    intro j hj
    have ha := PolyRaw.length_encode_nat_mono (le_of_add_le_left (hK j hj).1)
    have hb := PolyRaw.length_encode_nat_mono (le_of_add_le_left (hK j hj).2)
    omega
  · have hn := (PolyRaw.length_le_encode_list i.2.2.1).trans <|
      (PolyRaw.length_encode_fst_le i.2.2).trans <|
        (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    rw [List.length_map, List.length_range]
    exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)

/-- **TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineOpenShopTwoDelayValues_mem_NP :
    twoMachineOpenShopTwoDelayValuesDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn)))
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (Polynomial.X * (6 * Polynomial.X + 3)) fun i hi => ?_
  · cases hx : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) x <;>
      simp [twoMachineOpenShopTwoDelayValuesDec, hx]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
