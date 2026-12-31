/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Five-processor task scheduling with a makespan bound belongs to NP

A certificate gives one binary natural start time per task. The verifier checks
well-formedness, the completion deadline and the processor bound at the listed start times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open RCPSP (RCPSPInstance RCPSPFeasible)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-! ### The check on decoded instances -/

-- The tasks running at time `t` when the tasks of `i` have the start times `s`.
private def running (i : RCPSPInstance) (s : List ℕ) (t : ℕ) : List ℕ :=
  (List.range i.1.length).filter fun j =>
    decide (s.getD j 0 ≤ t ∧ t < s.getD j 0 + (i.1.getD j (0, 0)).1)

-- The check of the start times `s` against a decoded instance `i`: `i` is well formed, there is one
-- start time per task, every task is completed by the deadline, and at each listed start time the
-- running tasks need at most five processors.
private def check (i : RCPSPInstance) (s : List ℕ) : Bool :=
  i.2.1.isEmpty && decide (i.2.2.1 = 5) &&
    i.1.all (fun p => decide (0 < p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5)) && decide (s.length = i.1.length) &&
    (List.range i.1.length).all
      (fun j => decide (s.getD j 0 + (i.1.getD j (0, 0)).1 ≤ i.2.2.2)) &&
    s.all fun t => decide (((running i s t).map fun j => (i.1.getD j (0, 0)).2).sum ≤ 5)

private theorem polyCheck : PolyRaw fun z : RCPSPInstance × List ℕ => check z.1 z.2 := by
  unfold check running
  fun_prop

private theorem mem_running {i : RCPSPInstance} {s : List ℕ} {t j : ℕ} :
    j ∈ running i s t ↔ j < i.1.length ∧ s.getD j 0 ≤ t ∧
      t < s.getD j 0 + (i.1.getD j (0, 0)).1 := by
  simp [running]

/-! ### Correctness -/

-- Start times that pass the check make the instance well formed and feasible. If tasks running
-- together need more than five processors, then they also do at the latest of their start times.
private theorem check_sound {i : RCPSPInstance} {s : List ℕ} (h : check i s = true) :
    WellFormed i ∧ RCPSPFeasible i := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hp, hc⟩, hvalid⟩, hlen⟩, hdone⟩, hcap⟩ := h
  refine ⟨⟨by simp [RCPSP.WellFormed, hp], hp, hc, hvalid⟩, s, hlen, hdone, by simp [hp], ?_⟩
  rintro t - ⟨a, hnd, ha, hov⟩
  obtain ⟨k, hk, hmax⟩ := Multiset.exists_max_image (s := (a : Multiset ℕ)) (fun j => s.getD j 0)
    (fun h => by simp_all)
  obtain ⟨hk', hkt, -⟩ := ha k hk
  have hmem : s.getD k 0 ∈ s := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hk')]
    exact List.getElem_mem _
  obtain ⟨b, hb, hs⟩ : a.Subperm (running i s (s.getD k 0)) := hnd.subperm fun j hj =>
    mem_running.mpr ⟨(ha j hj).1, hmax j hj, hkt.trans_lt (ha j hj).2.2⟩
  rw [← (hb.map _).sum_eq] at hov
  exact absurd (hcap _ hmem) (not_le.mpr (hc ▸ hov.trans_le
    ((hs.map _).sum_le_sum fun _ _ => Nat.zero_le _)))

-- In a well-formed instance, the start times of a feasible schedule pass the check.
private theorem check_complete {i : RCPSPInstance} {s : List ℕ} (hw : WellFormed i)
    (hlen : s.length = i.1.length)
    (hdone : ∀ j < i.1.length, s.getD j 0 + (i.1.getD j (0, 0)).1 ≤ i.2.2.2)
    (hcap : ∀ t < i.2.2.2, ¬ ∃ a : List ℕ, a.Nodup ∧
      (∀ j ∈ a, j < i.1.length ∧ s.getD j 0 ≤ t ∧ t < s.getD j 0 + (i.1.getD j (0, 0)).1) ∧
      i.2.2.1 < (a.map fun j => (i.1.getD j (0, 0)).2).sum) : check i s = true := by
  obtain ⟨-, hp, hc, hvalid⟩ := hw
  simp only [check, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨hp, hc⟩, hvalid⟩, hlen⟩, hdone⟩, fun t ht => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have hk' := hlen ▸ hk
  have hend := hdone k hk'
  have hpos := (hvalid _ (List.getElem_mem hk')).1
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at hend
  by_contra! hov
  exact hcap _ (by omega) ⟨_, List.nodup_range.filter _, fun j => mem_running.mp, hc ▸ hov⟩

-- Start times of tasks that are all completed by the deadline, one per task, have an encoding of
-- length at most `ℓ (2 ℓ + 1)`, where `ℓ` is the length of the encoding of the instance.
private theorem length_certificate_le {i : RCPSPInstance} {s : List ℕ}
    (hlen : s.length = i.1.length)
    (hdone : ∀ j < i.1.length, s.getD j 0 + (i.1.getD j (0, 0)).1 ≤ i.2.2.2) :
    (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hn := PolyRaw.length_le_encode_list i.1
  have hi := PolyRaw.length_encode_prod i
  have hD := (PolyRaw.length_encode_snd_le i.2.2).trans
    ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le s _ fun t ht => ?_).trans
    (Nat.mul_le_mul (by omega) le_rfl)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have hend := hdone k (hlen ▸ hk)
  rw [List.getD_eq_getElem _ _ hk] at hend
  exact (PolyRaw.length_encode_nat_mono (by omega)).trans hD

/-- **FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem fiveProcessorTaskSizeMakespan_mem_NP :
    fiveProcessorTaskSizeMakespanDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RCPSPFeasible i)
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_prod (polyCanonical_list hc) hc))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod (polyDecodable_list hd) hd))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) (fun x => ?_)
    polyCheck (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold fiveProcessorTaskSizeMakespanDec
    cases bitDecode (α := RCPSPInstance) x <;> simp
  · rintro i ⟨hw, s, hlen, hdone, -, hcap⟩
    exact ⟨s, check_complete hw hlen hdone hcap, by simpa using length_certificate_le hlen hdone⟩

end MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
