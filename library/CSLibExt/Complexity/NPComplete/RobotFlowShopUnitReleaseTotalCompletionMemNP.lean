/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for the unit robot flow shop with release dates and total completion time

The certificate gives one row per job in input order: the two machine starts and the robot's
departure. The check compares every two rows at different positions, so a repeated row is rejected,
and adds up the completion times. The bound on total completion time bounds all three fields of
each row of a feasible schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)
open UnitFlowShopTransportationDelaysReleaseTimes
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := UnitFlowShopTransportationDelaysReleaseTimesInstance

-- The row `(s, d, c)` of a job: its start on `M₁`, the robot's departure and its start on `M₂`.
private abbrev Row := ℕ × ℕ × ℕ

-- A job `(r, t)` and its row `(s, d, c)`: `r ≤ s < d` and `d + t ≤ c`.
private def fits (p : (ℕ × ℕ) × Row) : Bool :=
  decide (p.1.1 ≤ p.2.1) && decide (p.2.1 < p.2.2.1) && decide (p.2.2.1 + p.1.2 ≤ p.2.2.2)

-- Two jobs with their rows: on each machine they start at different times, and the transport of
-- one of them ends by the departure of the other.
private def compatible (p q : (ℕ × ℕ) × Row) : Bool :=
  !decide (p.2.1 = q.2.1) && !decide (p.2.2.2 = q.2.2.2) &&
    (decide (p.2.2.1 + p.1.2 ≤ q.2.2.1) || decide (q.2.2.1 + q.1.2 ≤ p.2.2.1))

-- One row per job, each row fitting its job, every two rows at different positions compatible, and
-- total completion time at most the bound.
private def check (z : Instance × List Row) : Bool :=
  decide (z.2.length = z.1.1.length) && (z.1.1.zip z.2).all fits &&
    decide ((z.1.1.zip z.2).Pairwise fun p q => compatible p q = true) &&
    decide ((z.2.map fun r => r.2.2 + 1).sum ≤ z.1.2)

-- The rows read off from start times `σ` and departures `ρ` pass the check exactly when `σ` and
-- `ρ` form a robot flow shop schedule that respects the release dates and the bound.
private theorem check_ofFn (i : Instance) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    check (i, List.ofFn fun j => (σ 0 j, ρ j, σ 1 j)) = true ↔
      IsUnitRobotFlowShopSchedule (delay i) σ ρ ∧ (∀ j, releaseDate i j ≤ σ 0 j) ∧
        ∑ j, (σ 1 j + 1) ≤ i.2 := by
  have hz : i.1.zip (List.ofFn fun j => (σ 0 j, ρ j, σ 1 j)) =
      List.ofFn fun j : Job i => ((releaseDate i j, delay i j), σ 0 j, ρ j, σ 1 j) :=
    List.ext_getElem (by simp) fun k _ _ => by simp [releaseDate, delay]
  simp only [check, hz, fits, compatible, List.length_ofFn, List.pairwise_ofFn, List.map_ofFn,
    List.sum_ofFn, List.all_eq_true, List.forall_mem_ofFn_iff, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Function.comp_apply, true_and]
  constructor
  · rintro ⟨⟨hf, hp⟩, hK⟩
    have hp' (j k : Job i) (hjk : j ≠ k) : σ 0 j ≠ σ 0 k ∧ σ 1 j ≠ σ 1 k ∧
        (ρ j + delay i j ≤ ρ k ∨ ρ k + delay i k ≤ ρ j) := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact and_assoc.mp (hp h)
      · exact ⟨Ne.symm (hp h).1.1, Ne.symm (hp h).1.2, (hp h).2.symm⟩
    refine ⟨⟨⟨fun m => ⟨fun j k h => by_contra fun hjk => ?_, fun _ _ h => h⟩, fun j => ?_⟩,
      fun j => ⟨(hf j).1.2, (hf j).2⟩, fun j k hjk => (hp' j k hjk).2.2⟩, fun j => (hf j).1.1, hK⟩
    · fin_cases m
      exacts [(hp' j k hjk).1 h, (hp' j k hjk).2.1 h]
    · have := hf j
      omega
  · rintro ⟨⟨⟨hm, -⟩, hr, hd⟩, hrel, hK⟩
    exact ⟨⟨fun j => ⟨⟨hrel j, (hr j).1⟩, (hr j).2⟩, fun j k h =>
      ⟨⟨(hm 0).1.ne h.ne, (hm 1).1.ne h.ne⟩, hd j k h.ne⟩⟩, hK⟩

attribute [local fun_prop] PolyRaw.zip PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise in
/-- **F2;R1|p_ij=1;t_i;r_i|ΣC_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitReleaseTotalCompletion_mem_NP :
    robotFlowShopUnitReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw check := by
    unfold check fits compatible
    fun_prop
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := RobotFlowShopUnitReleaseTotalCompletionFeasible)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn' hn')) hn')
    (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn)))
    (polyDecodable_list (polyDecodable_prod hn' (polyDecodable_prod hn' hn')))
    (fun x => ?_) hV (fun i c h => ?_)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · unfold robotFlowShopUnitReleaseTotalCompletionDec
    cases bitDecode (α := Instance) x <;> simp [WellFormed]
  · have hl : c.length = i.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    let r (j : Job i) : Row := c[j.val]'(hl.symm ▸ j.isLt)
    have hc : c = List.ofFn fun j => ((r j).1, (r j).2.1, (r j).2.2) :=
      List.ext_getElem (by simp [hl]) fun k _ _ => by simp [r]
    rw [hc] at h
    exact ⟨_, _, (check_ofFn i ![fun j => (r j).1, fun j => (r j).2.2] fun j => (r j).2.1).mp h⟩
  · rintro i ⟨σ, ρ, h⟩
    refine ⟨_, (check_ofFn i σ ρ).mpr h, ?_⟩
    obtain ⟨⟨-, hr, -⟩, -, hK⟩ := h
    have hs : i.2.size ≤ (bitEncode i).length := by
      simpa only [BinaryNatEncoding.length_bitEncode] using PolyRaw.length_encode_snd_le i
    have hj := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine (PolyRaw.length_encode_list_le _ (5 * i.2.size + 2) ?_).trans ?_
    · simp only [List.forall_mem_ofFn_iff]
      intro j
      have h₁ : σ 1 j + 1 ≤ i.2 := (Finset.single_le_sum (f := fun j => σ 1 j + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
      obtain ⟨h₂, h₃⟩ := hr j
      have hs₀ := Nat.size_le_size (show σ 0 j ≤ i.2 by omega)
      have hs₁ := Nat.size_le_size (show ρ j ≤ i.2 by omega)
      have hs₂ := Nat.size_le_size (show σ 1 j ≤ i.2 by omega)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Nat.mul_le_mul hj (by omega)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
