/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockRecoveryDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HittingSetSatDecPolyManyOneRedHittingSet
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DEADLOCK RECOVERY

This module proves `satDec_polyManyOneRed_deadlockRecovery`. The reduction composes the SAT to
HITTING SET reduction `HittingSet.satDec_polyManyOneRed_hittingSet` with a map from HITTING SET
instances to DEADLOCK RECOVERY instances.

Every set `c` of the collection becomes a resource with `|c| + 1` units. Every element that occurs
in the collection becomes a process of cost `1` that holds one unit of each set it belongs to. One
further process, of cost `K + 1`, holds one unit of every set, so the budget `K` never allows
aborting it. All units are held, and every process requests one unit of every resource. If the
aborted elements meet every set, then one unit of every resource is free and the remaining processes
finish in any order; if they miss a set, then no unit of its resource is free and no remaining
process can start. An empty collection gives an instance without processes, and malformed or
undecodable HITTING SET instances go to a malformed instance.

Leung and Lai reduce from 3-PARTITION instead.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open HittingSet (HittingSetInstance HittingSetFeasible hittingSetDec)
open Cslib.Algorithms.Concurrency.DeadlockDetection

/-! ### The instance of a collection of sets -/

-- The labels of the processes: `[x]` for each element `x` of a set in `C`, and `[]` for the
-- expensive process. There are no labels when `C` is empty.
private def labels (C : List (List ℕ)) : List (List ℕ) :=
  (C.flatMap fun c => [] :: c.map fun x => [x]).dedup

-- The process with label `l` holds one unit of each set that contains all entries of `l`, and
-- requests one unit of every set.
private def proc (C : List (List ℕ)) (K : ℕ) (l : List ℕ) : ℕ × List ℕ × List ℕ :=
  (if l = [] then K + 1 else 1,
    C.map (fun c => if l.all fun x => decide (x ∈ c) then 1 else 0), C.map fun _ => 1)

private def build (C : List (List ℕ)) (K : ℕ) : DeadlockRecoveryInstance :=
  (C.map fun c => c.length + 1, (labels C).map (proc C K), K)

variable {C : List (List ℕ)} {K : ℕ}

private theorem mem_labels {l : List ℕ} :
    l ∈ labels C ↔ ∃ c ∈ C, l = [] ∨ ∃ x ∈ c, [x] = l := by
  simp [labels]

private theorem numResources_build : numResources (build C K) = C.length := by
  simp [numResources, build]

private theorem bound_build {j : ℕ} (hj : j < C.length) :
    bound (build C K) j = C[j].length + 1 := by
  simp [bound, build, List.getD_eq_getElem?_getD, hj]

-- The label of a process.
private def label (q : Fin (build C K).2.1.length) : List ℕ :=
  (labels C)[q.val]'(by simpa [build] using q.isLt)

private theorem label_mem (q : Fin (build C K).2.1.length) : label q ∈ labels C :=
  List.getElem_mem _

private theorem label_injective : Function.Injective (label (C := C) (K := K)) := fun _ _ h =>
  Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp h)

private theorem exists_label {l : List ℕ} (hl : l ∈ labels C) :
    ∃ q : Fin (build C K).2.1.length, label q = l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
  exact ⟨⟨k, by simpa [build] using hk⟩, rfl⟩

private theorem getElem_build (q : Fin (build C K).2.1.length) :
    (build C K).2.1[q] = proc C K (label q) :=
  List.getElem_map _

private theorem cost_build (q : Fin (build C K).2.1.length) :
    cost (build C K) q = if label q = [] then K + 1 else 1 := by
  rw [cost, getElem_build, proc]

private theorem request_build (q : Fin (build C K).2.1.length) {j : ℕ} (hj : j < C.length) :
    request (build C K) q j = 1 := by
  rw [request, getElem_build]
  simp [proc, List.getD_eq_getElem?_getD, hj]

private theorem alloc_build (q : Fin (build C K).2.1.length) {j : ℕ} (hj : j < C.length) :
    alloc (build C K) q j = if ∀ x ∈ label q, x ∈ C[j] then 1 else 0 := by
  rw [alloc, getElem_build]
  simp [proc, List.getD_eq_getElem?_getD, hj]

-- All units of every resource are held.
private theorem sum_alloc_build (hC : ∀ c ∈ C, c.Nodup) {j : ℕ} (hj : j < C.length) :
    ∑ q, alloc (build C K) q j = bound (build C K) j := by
  classical
  have hc : C[j] ∈ C := List.getElem_mem hj
  rw [bound_build hj, Finset.sum_congr rfl fun q _ => alloc_build q hj, ← Finset.card_filter,
    ← Finset.card_image_of_injective _ label_injective]
  have h : (Finset.univ.filter fun q : Fin (build C K).2.1.length =>
      ∀ x ∈ label q, x ∈ C[j]).image label = ([] :: C[j].map fun x => [x]).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨-, -, h | ⟨x, -, h⟩⟩ := mem_labels.mp (label_mem q)
      · exact .inl h
      · exact .inr ⟨x, hq x (by simp [← h]), h⟩
    · intro h
      obtain ⟨q, rfl⟩ := exists_label (K := K) (mem_labels.mpr ⟨_, hc, h⟩)
      refine ⟨q, ?_, rfl⟩
      rcases h with h | ⟨x, hx, h⟩
      · simp [h]
      · simpa [← h] using hx
  rw [h, List.toFinset_card_of_nodup]
  · simp
  · simpa using (hC _ hc).map fun _ _ h => by simpa using h

private theorem wellFormed_build (hC : ∀ c ∈ C, c.Nodup) (hne : ∀ c ∈ C, c ≠ []) :
    WellFormed (build C K) := by
  refine ⟨fun p hp => ?_, fun j hj => ?_, fun p j hj => ?_, fun p => ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
    simp [numResources_build, proc]
  · rw [numResources_build] at hj
    exact (sum_alloc_build hC hj).le
  · rw [numResources_build] at hj
    have := List.length_pos_iff.mpr (hne _ (List.getElem_mem hj))
    rw [alloc_build p hj, request_build p hj, bound_build hj]
    split_ifs <;> omega
  · obtain ⟨c, hc, -⟩ := mem_labels.mp (label_mem p)
    have hj := List.length_pos_of_mem hc
    refine ⟨0, by rwa [numResources_build], ?_⟩
    rw [request_build p hj, sum_alloc_build hC hj]
    omega

-- Processes whose requests fit in the free amounts finish in any order.
private theorem reduces_of_forall {P R : Type} {S : State P R} :
    ∀ (L : List P) (work : R → ℕ), (∀ p ∈ L, S.request p ≤ work) → S.Reduces work L
  | [], _, _ => trivial
  | p :: L, work, h => ⟨h p (by simp), reduces_of_forall L _ fun q hq =>
      (h q (by simp [hq])).trans (le_add_of_nonneg_right fun _ => Nat.zero_le _)⟩

-- The free amount of a resource is the amount that the aborted processes hold.
private theorem free_build (hC : ∀ c ∈ C, c.Nodup) (A : Finset (Fin (build C K).2.1.length))
    (j : Fin (numResources (build C K))) :
    free (build C K) A j = ∑ q ∈ A, alloc (build C K) q j := by
  have hj : j.val < C.length := by simpa [numResources_build] using j.isLt
  rw [free, ← sum_alloc_build hC hj, ← Finset.sum_add_sum_compl A, Nat.add_sub_cancel]

private theorem feasible_build {n : ℕ} (hC : ∀ c ∈ C, c.Nodup ∧ ∀ x ∈ c, x < n) :
    DeadlockRecoveryFeasible (build C K) ↔ HittingSetFeasible (n, C, K) := by
  classical
  have hC' : ∀ c ∈ C, c.Nodup := fun c hc => (hC c hc).1
  constructor
  · rintro ⟨A, hA, L, -, hL, hred⟩
    have hcost : ∀ q ∈ A, cost (build C K) q ≤ K := fun q hq =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans hA
    refine ⟨Finset.univ.filter fun x => ∃ q ∈ A, label q = [x.val], ?_, fun c hc => ?_⟩
    · have hsub : (Finset.univ.filter fun x : Fin n => ∃ q ∈ A, label q = [x.val]).image
          Fin.val ⊆ A.image fun q => (label q).headD 0 := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨y, ⟨q, hq, h⟩, rfl⟩ := hx
        exact ⟨q, hq, by simp [h]⟩
      calc _ = _ := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ A.card := Finset.card_image_le
        _ = ∑ q ∈ A, 1 := Finset.card_eq_sum_ones A
        _ ≤ ∑ q ∈ A, cost (build C K) q := Finset.sum_le_sum fun q _ => by
          rw [cost_build]; split_ifs <;> omega
        _ ≤ K := hA
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_contra hmiss
      push Not at hmiss
      have hfree : free (build C K) A ⟨j, by rwa [numResources_build]⟩ = 0 := by
        rw [free_build hC']
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [alloc_build q hj, ite_eq_right]
        intro hq'
        obtain ⟨c, hc, h | ⟨x, hx, h⟩⟩ := mem_labels.mp (label_mem q)
        · have := hcost q hq
          rw [cost_build, ite_eq_left h] at this
          omega
        · exact hmiss ⟨x, (hC c hc).2 x hx⟩ (by simpa using ⟨q, hq, h.symm⟩)
            (hq' x (by simp [← h]))
      obtain ⟨q, hq⟩ := exists_label (K := K) (mem_labels.mpr ⟨_, hc, .inl rfl⟩)
      have hqL : q ∈ L := (hL q).mpr fun h => by
        have := hcost q h
        rw [cost_build, ite_eq_left hq] at this
        omega
      cases L with
      | nil => simp at hqL
      | cons p L =>
        have : request (build C K) p j ≤ _ := hred.1 ⟨j, by rwa [numResources_build]⟩
        rw [hfree, request_build p hj] at this
        omega
  · rintro ⟨S, hS, hmeet⟩
    let A := Finset.univ.filter fun q : Fin (build C K).2.1.length => ∃ x ∈ S, label q = [x.val]
    have hAS : A.card ≤ S.card :=
      Finset.card_le_card_of_forall_subsingleton (fun q x => label q = [x.val])
        (fun q hq => (Finset.mem_filter.mp hq).2)
        fun x _ q hq q' hq' =>
          have h : label q = [x.val] := hq.2
          have h' : label q' = [x.val] := hq'.2
          label_injective (h.trans h'.symm)
    refine ⟨A, ?_, Aᶜ.toList, Finset.nodup_toList _, by simp, reduces_of_forall _ _ ?_⟩
    · refine le_trans (le_of_eq ?_) (hAS.trans hS)
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨x, -, hx⟩ := (Finset.mem_filter.mp hq).2
      simp [cost_build, hx]
    · intro p _ j
      have hj : j.val < C.length := by simpa [numResources_build] using j.isLt
      obtain ⟨x, hxS, hx⟩ := hmeet _ (List.getElem_mem hj)
      obtain ⟨q, hq⟩ := exists_label (K := K)
        (mem_labels.mpr ⟨_, List.getElem_mem hj, .inr ⟨x.val, hx, rfl⟩⟩)
      have hqA : q ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, hq⟩
      have h1 : alloc (build C K) q j = 1 := by
        rw [alloc_build q hj, ite_eq_left]
        simpa [hq] using hx
      calc request (build C K) p j = alloc (build C K) q j := by rw [request_build p hj, h1]
        _ ≤ ∑ q ∈ A, alloc (build C K) q j :=
          Finset.single_le_sum (f := fun q => alloc (build C K) q j)
            (fun _ _ => Nat.zero_le _) hqA
        _ = free (build C K) A j := (free_build hC' A j).symm

/-! ### The reduction -/

-- One process without resources: it is not blocked, so the instance is malformed.
private def malformed : DeadlockRecoveryInstance := ([], [(0, [], [])], 0)

private def reduce (i : HittingSetInstance) : DeadlockRecoveryInstance :=
  if (i.2.1.all fun c => decide (c.dedup = c) && c.all fun x => decide (x < i.1)) = true ∧
    0 < i.2.2 ∧ i.2.2 < i.1 + 1 then build i.2.1 i.2.2 else malformed

private theorem dec_malformed : deadlockRecoveryDec (bitEncode malformed) = false := by
  simp [deadlockRecoveryDec, bitDecode_bitEncode, malformed, WellFormed, numResources]

private theorem dec_reduce (i : HittingSetInstance) :
    deadlockRecoveryDec (bitEncode (reduce i)) = hittingSetDec (bitEncode i) := by
  obtain ⟨n, C, K⟩ := i
  have hiff : ((C.all fun c => decide (c.dedup = c) && c.all fun x => decide (x < n)) = true ∧
      0 < K ∧ K < n + 1) ↔ HittingSet.WellFormed (n, C, K) := by
    simp [HittingSet.WellFormed, List.dedup_eq_self]
  by_cases h : HittingSet.WellFormed (n, C, K)
  · rw [reduce, ite_eq_left (hiff.mpr h), Bool.eq_iff_iff]
    simp only [deadlockRecoveryDec, hittingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
    rw [feasible_build h.1, and_iff_right h]
    refine and_iff_right_of_imp fun hf => wellFormed_build (fun c hc => (h.1 c hc).1) ?_
    rintro _ hc rfl
    obtain ⟨S, -, hS⟩ := hf
    obtain ⟨x, -, hx⟩ := hS _ hc
    simp at hx
  · rw [reduce, ite_eq_right (hiff.not.mpr h), dec_malformed]
    simp [hittingSetDec, bitDecode_bitEncode, h]

-- Undecodable inputs of HITTING SET go to the malformed instance.
private theorem dec_elim (x : List Bool) :
    deadlockRecoveryDec
      (bitEncode ((bitDecode (α := HittingSetInstance) x).elim malformed reduce)) =
        hittingSetDec x := by
  cases h : bitDecode (α := HittingSetInstance) x with
  | none => exact dec_malformed.trans (by simp only [hittingSetDec, h])
  | some i => exact (dec_reduce i).trans (by simp only [hittingSetDec, h, bitDecode_bitEncode])

private theorem polyReduce : PolyRaw reduce := by
  unfold reduce build labels proc
  fun_prop

/-- **SAT reduces to DEADLOCK RECOVERY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Johnson (1983, 1984), NP-completeness column; Leung and Lai
(1979). -/
public theorem satDec_polyManyOneRed_deadlockRecovery :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deadlockRecoveryDec := by
  obtain ⟨f, hf, hdec⟩ := HittingSet.satDec_polyManyOneRed_hittingSet
  have hc : PolyCanonical HittingSetInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable HittingSetInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
      FrameLoop.polyDecodable_nat)
  refine ⟨_, (hf.comp (PolyRaw.decodeElim hc hd polyReduce malformed)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  exact (hdec x).trans (dec_elim (f x)).symm

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
