/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-processor multiprocessor-task open shop belongs to NP

The verifier reads a table of start times and computes finish times from the processing times.
It scans the jobs and stages of the instance, never the time slots up to the binary makespan
bound. For a well-formed instance, a feasible schedule meeting that bound gives an accepted
table with one entry per task, each no larger than the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

private abbrev Table := List (List ℕ)

-- Missing entries mean a start at time zero, so every table defines a schedule candidate.
private def start (c : Table) (j s : ℕ) : ℕ := (c.getD j []).getD s 0

private def finish (i : MultipurposeFlowShopThreeJobsInstance) (c : Table) (j s : ℕ) : ℕ :=
  start c j s + (i.2.2.1.getD j []).getD s 0

-- This also handles empty intervals, which occur for zero processing times.
private def separate (i : MultipurposeFlowShopThreeJobsInstance) (c : Table) (j s k t : ℕ) : Bool :=
  decide (min (finish i c j s) (finish i c k t) ≤ max (start c j s) (start c k t))

private def check (i : MultipurposeFlowShopThreeJobsInstance) (c : Table) : Bool :=
  let jobs := List.range i.2.2.1.length
  let stages := List.range i.2.1.length
  letI : Decidable (WellFormed i) := by unfold WellFormed StagesWellFormed; infer_instance
  decide (WellFormed i) &&
    (jobs.all fun j => stages.all fun s => stages.all fun t =>
      decide (s = t) || separate i c j s j t) &&
    (jobs.all fun j => stages.all fun s => jobs.all fun k => stages.all fun t =>
      (decide (j = k) && decide (s = t)) ||
        !(i.2.1.getD s []).any (fun b => decide (b ∈ i.2.1.getD t [])) || separate i c j s k t) &&
    (jobs.all fun j => stages.all fun s => decide (finish i c j s ≤ i.2.2.2))

private theorem check_iff (i : MultipurposeFlowShopThreeJobsInstance) (c : Table) :
    check i c = true ↔ WellFormed i ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (fun j s => start c j s) ∧
      ∀ j, completionTime (processingTime i) (fun j s => start c j s) j ≤ i.2.2.2 := by
  simp only [check, separate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range]
  simp only [IsMPTOpenShopSchedule, completionTime,
    Finset.sup_le_iff, Finset.mem_univ, forall_const, processingTime, List.get_eq_getElem,
    ← List.getD_eq_getElem _ [], ← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    Fin.forall_iff, finish, ne_eq, Prod.mk.injEq, Fin.mk.injEq, and_assoc, or_assoc,
    imp_iff_not_or, not_not]

-- Compare processor sets by mutual inclusion, ignoring list order and repetitions.
private theorem polyDistinct {α : Type} [BitstringEncoding α] {μ : α → List (List ℕ)}
    (hμ : PolyRaw μ) : PolyRaw (fun a => decide ((μ a).map List.toFinset).Nodup) := by
  refine (PolyRaw.listPairwise (R := fun _ M N =>
    !(M.all (fun b => decide (b ∈ N)) && N.all (fun b => decide (b ∈ M)))) hμ
    (by fun_prop)).congr fun a => ?_
  rw [decide_eq_decide]
  simp only [List.nodup_iff_pairwise_ne, List.pairwise_map, ne_eq, Finset.Subset.antisymm_iff,
    Finset.subset_iff, List.mem_toFinset, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

attribute [local fun_prop] PolyRaw.le polyDistinct

private theorem polyCheck : PolyRaw (fun z : MultipurposeFlowShopThreeJobsInstance × Table =>
    check z.1 z.2) := by
  simp only [check, WellFormed, StagesWellFormed, separate, finish, start, ne_eq,
    Bool.decide_and, List.decide_forall_mem, decide_not, min_le_iff, le_max_iff, Bool.decide_or]
  fun_prop

private def witness (i : MultipurposeFlowShopThreeJobsInstance) (σ : Job i → Stage i → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (σ j)

private theorem witness_length {i : MultipurposeFlowShopThreeJobsInstance} {σ : Job i → Stage i → ℕ}
    (hb : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    let n := (bitEncode i).length
    (bitEncode (witness i σ)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  intro n
  have hr := PolyRaw.length_encode_snd_le i
  have hj := (PolyRaw.length_encode_snd_le i.2).trans hr
  have jobs := (PolyRaw.length_le_encode_list i.2.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2.2).trans hj)
  have stages := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans hr)
  refine (PolyRaw.length_encode_list_le _ (n * (2 * n + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa only [witness, List.length_ofFn] using jobs))
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine (PolyRaw.length_encode_list_le _ n ?_).trans
    (Nat.mul_le_mul_right _ (by simpa only [List.length_ofFn] using stages))
  intro x hx
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
  have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
    (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hb j)
  exact (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans he)).trans
    ((PolyRaw.length_encode_snd_le i.2.2).trans hj)

/-- **`OMPT3||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopThreeMachines_mem_NP :
    multiprocessorTaskOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have ct := polyCanonical_list (polyCanonical_list cn)
  have dn := polyDecodable_nat
  have dt := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (α := MultipurposeFlowShopThreeJobsInstance)
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopThreeMachinesFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ct (polyCanonical_prod ct cn)))
    (polyDecodable_prod dn (polyDecodable_prod dt (polyDecodable_prod dt dn)))
    ct dt (fun x => ?_) polyCheck ?_
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x <;>
      simp [multiprocessorTaskOpenShopThreeMachinesDec, hx]
  · intro i c h
    obtain ⟨hw, hs, hb⟩ := (check_iff i c).mp h
    exact ⟨hw, fun j s => start c j s, hs, hb⟩
  · rintro i ⟨hw, σ, hs, hb⟩
    refine ⟨witness i σ, (check_iff _ _).mpr ?_, by simpa using witness_length hb⟩
    have hstart : (fun (j : Job i) (s : Stage i) => start (witness i σ) j s) = σ := by
      funext j s
      simp only [start, witness, List.getD_eq_getElem, List.length_ofFn, Fin.isLt,
        List.getElem_ofFn, Fin.eta]
    rw [hstart]
    exact ⟨hw, hs, hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines
