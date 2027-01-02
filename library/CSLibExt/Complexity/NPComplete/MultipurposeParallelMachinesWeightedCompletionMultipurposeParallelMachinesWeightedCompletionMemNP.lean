/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn

/-!
# Multipurpose parallel-machine scheduling with weighted completion times belongs to NP

* `multipurposeParallelMachinesWeightedCompletion_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)

private abbrev Inst := MultipurposeParallelTwoMachinesWeightedCompletionInstance

-- The processing time and the machine set of job `j`, read as `(0, [])` when there is no job `j`.
private def entry (i : Inst) (j : ℕ) : ℕ × List ℕ := (i.1.2.1.getD j []).getD 0 (0, [])

/-! ### Schedules indexed by job numbers -/

-- A well-formed instance is feasible exactly when every job number `j` can be given a machine `a j`
-- of its set and a start time `s j` such that different jobs of positive length on one machine do
-- not overlap and the total weighted completion time is within the bound.
private theorem feasible_iff {i : Inst} (hw : WellFormed i) :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible i ↔ ∃ a s : ℕ → ℕ,
      (∀ j ∈ Finset.range i.1.2.1.length, a j ∈ (entry i j).2) ∧
      (∀ j ∈ Finset.range i.1.2.1.length, ∀ k ∈ Finset.range i.1.2.1.length, j ≠ k → a j = a k →
        0 < (entry i j).1 → 0 < (entry i k).1 →
          s j + (entry i j).1 ≤ s k ∨ s k + (entry i k).1 ≤ s j) ∧
      ∑ j ∈ Finset.range i.1.2.1.length, i.2.getD j 0 * (s j + (entry i j).1) ≤ i.1.2.2 := by
  have hl (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length = 1 := hw.1.2.2 _ (List.get_mem _ j)
  have h0 (t : Operation i.1) : t.2.1 = 0 := by
    have := t.2.2
    have := hl t.1
    omega
  let φ (t : Operation i.1) : ℕ := t.1
  have hφ : Function.Injective φ := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    obtain rfl : j = j' := Fin.ext h
    exact congrArg _ (Fin.ext ((h0 ⟨j, k⟩).trans (h0 ⟨j, k'⟩).symm))
  have hr : Finset.range i.1.2.1.length = Finset.univ.image φ := by
    ext j
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨⟨j, h⟩, ⟨0, (hl ⟨j, h⟩).symm ▸ one_pos⟩⟩, rfl⟩, fun ⟨t, h⟩ => h ▸ t.1.2⟩
  have he (t : Operation i.1) : entry i (φ t) = (opLength i.1 t, eligible i.1 t) := by
    simp [entry, φ, opLength, eligible, ← h0 t]
  simp only [hr, Finset.forall_mem_image, Finset.sum_image hφ.injOn, he, Finset.mem_univ,
    forall_true_left]
  unfold MultipurposeParallelTwoMachinesWeightedCompletionFeasible
  rw [hφ.surjective_comp_right.exists]
  refine exists_congr fun a => ?_
  rw [hφ.surjective_comp_right.exists]
  refine exists_congr fun s => ?_
  rw [IsMPMJobShopSchedule, and_assoc, and_assoc]
  refine and_congr Iff.rfl (and_congr (by simp [hφ.ne_iff]) (and_iff_right fun j k k' h => ?_))
  have : k'.1 = 0 := h0 ⟨j, k'⟩
  omega

-- If the intervals `[s k, s k + p k)` of positive length, for `k` in a finite set `B`, are pairwise
-- disjoint and end by time `T`, then their total length is at most `T`.
private theorem sum_le_of_disjoint {B : Finset ℕ} {s p : ℕ → ℕ} {T : ℕ}
    (h : ∀ k ∈ B, ∀ l ∈ B, k ≠ l → 0 < p k → 0 < p l → s k + p k ≤ s l ∨ s l + p l ≤ s k)
    (hT : ∀ k ∈ B, 0 < p k → s k + p k ≤ T) : ∑ k ∈ B, p k ≤ T := by
  have hc := Finset.card_biUnion (t := fun k => Finset.Ico (s k) (s k + p k))
    fun k hk l hl hne => Finset.disjoint_left.mpr fun x hx hy => by
      have := h k hk l hl hne
      simp only [Finset.mem_Ico] at hx hy
      omega
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  rw [← hc, ← Finset.card_range T]
  refine Finset.card_le_card (Finset.biUnion_subset.mpr fun k hk x hx => ?_)
  have := hT k hk
  simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
  omega

/-! ### The check on decoded data -/

-- The entry of job `j` in a certificate `c`: its machine and its priority.
private def row (c : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := c.getD j (0, 0)

-- The start time of job `j` when every machine runs the jobs that `c` gives it without idle time,
-- in increasing order of their priorities and, for equal priorities, of their numbers.
private def start (i : Inst) (c : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (((List.range i.1.2.1.length).filter fun k => (row c k).1 = (row c j).1 ∧
    ((row c k).2 < (row c j).2 ∨ (row c k).2 = (row c j).2 ∧ k < j)).map fun k => (entry i k).1).sum

open Classical in
-- The check of a certificate: the instance is well formed, every job runs on a machine of its set,
-- and the total weighted completion time for the start times `start` is within the bound.
private noncomputable def check (z : Inst × List (ℕ × ℕ)) : Bool :=
  decide (WellFormed z.1) &&
    ((List.range z.1.1.2.1.length).all fun j => decide ((row z.2 j).1 ∈ (entry z.1 j).2)) &&
    decide (((List.range z.1.1.2.1.length).map fun j =>
      z.1.2.getD j 0 * (start z.1 z.2 j + (entry z.1 j).1)).sum ≤ z.1.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyRaw_check : PolyRaw check := by
  classical
  have hw : PolyRaw fun z : Inst × List (ℕ × ℕ) => decide (WellFormed z.1) := by
    refine PolyRaw.congr (f := fun z => (z.1.1.2.1.all fun job => !job.isEmpty) &&
      (z.1.1.2.1.all fun job => job.all fun o => !o.2.isEmpty) &&
      (z.1.1.2.1.all fun job => job.all fun o => o.2.all fun M => decide (1 ≤ M ∧ M ≤ z.1.1.1)) &&
      decide (0 < z.1.1.1) && (z.1.1.2.1.all fun job => decide (job.length = 1)) &&
      decide (z.1.2.length = z.1.1.2.1.length)) (by fun_prop) fun z => Bool.eq_iff_iff.mpr ?_
    simp [WellFormed, MultipurposeParallelMachinesMakespan.WellFormed, MPMWellFormed, and_assoc]
  unfold check start entry row
  simp only [Bool.decide_and, Bool.decide_or]
  fun_prop

-- An instance with an accepted certificate is well formed and feasible: the machines in `c` and the
-- start times `start` form a schedule.
private theorem sound (i : Inst) (c : List (ℕ × ℕ)) (h : check (i, c) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, he⟩, hK⟩ := h
  have key {j k : ℕ} (hj : j ∈ Finset.range i.1.2.1.length) (hm : (row c j).1 = (row c k).1)
      (h : (row c j).2 < (row c k).2 ∨ (row c j).2 = (row c k).2 ∧ j < k) :
      start i c j + (entry i j).1 ≤ start i c k := by
    change ∑ u ∈ Finset.range _ with _, (entry i u).1 + _ ≤ ∑ u ∈ Finset.range _ with _, _
    rw [add_comm, ← Finset.sum_insert (f := fun u => (entry i u).1) (by simp)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    simp only [Finset.mem_insert, Finset.mem_filter] at hu ⊢
    rcases hu with rfl | ⟨hu, hm', h'⟩
    · exact ⟨hj, hm, h⟩
    · exact ⟨hu, hm'.trans hm, by omega⟩
  refine ⟨hw, (feasible_iff hw).mpr ⟨fun j => (row c j).1, start i c, by simpa using he,
    fun j hj k hk hne hm _ _ => ?_, hK⟩⟩
  rcases (by omega : ((row c j).2 < (row c k).2 ∨ (row c j).2 = (row c k).2 ∧ j < k) ∨
    ((row c k).2 < (row c j).2 ∨ (row c k).2 = (row c j).2 ∧ k < j)) with h | h
  · exact .inl (key hj hm h)
  · exact .inr (key hk hm.symm h)

-- A well-formed feasible instance has an accepted certificate with one entry per job, in which each
-- machine number is at most the number of machines and each priority at most the number of jobs.
private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ c, check (i, c) = true ∧ c.length = i.1.2.1.length ∧
      ∀ r ∈ c, r.1 ≤ i.1.1 ∧ r.2 ≤ i.1.2.1.length := by
  obtain ⟨a, s, he, hd, hK⟩ := (feasible_iff hw).mp hf
  -- Jobs of length `0` come first, the other jobs in the order of their completion times.
  let f (j : Fin i.1.2.1.length) : ℕ := if (entry i j).1 = 0 then 0 else s j + (entry i j).1
  let c := List.ofFn fun j : Fin i.1.2.1.length => (a j, ((Tuple.sort f).symm j : ℕ))
  have hc {j : ℕ} (hj : j < i.1.2.1.length) :
      row c j = (a j, ((Tuple.sort f).symm ⟨j, hj⟩ : ℕ)) := by simp [row, c, hj]
  have hs {j : ℕ} (hj : j < i.1.2.1.length) : start i c j ≤ s j := by
    refine sum_le_of_disjoint (B := {k ∈ Finset.range i.1.2.1.length | _}) (s := s)
      (p := fun k => (entry i k).1) (fun k hk l hl hne => ?_) fun k hk hp => ?_
    · simp only [Finset.mem_filter, Finset.mem_range] at hk hl
      have hm := hk.2.1.trans hl.2.1.symm
      rw [hc hk.1, hc hl.1] at hm
      exact hd k (by simp [hk]) l (by simp [hl]) hne hm
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk, hm, hr⟩ := hk
      have hne : k ≠ j := by rintro rfl; omega
      rw [hc hk, hc hj] at hm hr
      have hf : f ⟨k, hk⟩ ≤ f ⟨j, hj⟩ := by
        simpa using Tuple.monotone_sort f (a := (Tuple.sort f).symm ⟨k, hk⟩)
          (b := (Tuple.sort f).symm ⟨j, hj⟩) (by omega)
      have := hd k (by simpa) j (by simpa) hne hm
      simp only [f] at hf
      split_ifs at hf <;> omega
  refine ⟨c, ?_, List.length_ofFn, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw, fun j hj => ?_⟩, (Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (hs (Finset.mem_range.mp hj)) _)).trans hK⟩
    rw [hc (List.mem_range.mp hj)]
    exact he j (by simpa using hj)
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hl := hw.1.2.2 _ (List.get_mem i.1.2.1 j)
    refine ⟨(hw.1.1.2.2.2 _ (List.get_mem i.1.2.1 j) (entry i j) ?_ _
      (he j (by simp))).2, (Fin.isLt _).le⟩
    rw [entry, List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ (hl.symm ▸ one_pos)]
    exact List.getElem_mem _

/-- **`PMPM||Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelMachinesWeightedCompletion_mem_NP :
    multipurposeParallelMachinesWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun i : Inst => (i.1.1, i.1.2.1.length))
    (by fun_prop)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_list hn)))) hn))
      (polyCanonical_list hn))
    (polyDecodable_prod (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_list hd)))) hd))
      (polyDecodable_list hd))
    (polyCanonical_list (polyCanonical_prod hn hn)) (polyDecodable_list (polyDecodable_prod hd hd))
    (fun x => ?_) polyRaw_check sound (Polynomial.X * (2 * q + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := Inst) x <;>
      simp [multipurposeParallelMachinesWeightedCompletionDec, h]
  · obtain ⟨c, hc, hl, hr⟩ := complete hw hf
    refine ⟨c, hc, (PolyRaw.length_encode_list_le c _ fun r h => le_trans ?_ (hq i)).trans ?_⟩
    · have h₁ := PolyRaw.length_encode_nat_mono (hr r h).1
      have h₂ := PolyRaw.length_encode_nat_mono (hr r h).2
      simp only [PolyRaw.length_encode_prod]
      omega
    · have h₁ := PolyRaw.length_le_encode_list i.1.2.1
      have h₂ := PolyRaw.length_encode_prod i
      have h₃ := PolyRaw.length_encode_prod i.1
      have h₄ := PolyRaw.length_encode_prod i.1.2
      simpa using (by omega : c.length ≤ (bitEncode i).length)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
