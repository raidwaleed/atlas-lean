/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# MPT flow shop with three jobs belongs to NP

A certificate is the table of start times `σ j s`, one row per job; a missing entry reads as zero.
The verifier checks that the instance is well formed. For every operation it computes the
finishing time `σ j s + p_js` by binary addition and checks that it is at most `K`, that the next
operation of the job starts no earlier, and that two different operations whose machine sets share
a machine occupy disjoint intervals. Every start time of a schedule meeting `K` is at most `K`, so
a yes-instance has an accepted certificate whose encoded length is at most quadratic in that of
the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTFlowShopSchedule)

-- Two half-open intervals of naturals are disjoint when one of them is empty or one ends before
-- the other starts.
private theorem disjoint_Ico_iff (a b c d : ℕ) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ (b ≤ a ∨ d ≤ c) ∨ (b ≤ c ∨ d ≤ a) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  omega

/-! ### The certificate check -/

-- An entry of a table, zero when missing.
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ := (T.getD j []).getD s 0

-- The instance is well formed; two machine sets differ when one of them has a machine that the
-- other lacks.
private def shape (i : MultipurposeFlowShopThreeJobsInstance) : Bool :=
  !i.2.1.isEmpty && (i.2.1.all fun M => M.all fun k => decide (k < i.1)) &&
    decide (i.2.1.Pairwise fun M N =>
      ((M.any fun k => !decide (k ∈ N)) || N.any fun k => !decide (k ∈ M)) = true) &&
    decide (i.2.2.1.length = 3) &&
    (i.2.2.1.all fun row => decide (row.length = i.2.1.length)) && i.2.1.all fun M => !M.isEmpty

-- The test `p j s` holds for every job `j` and stage `s`.
private def ops (i : MultipurposeFlowShopThreeJobsInstance) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range i.2.2.1.length).all fun j => (List.range i.2.1.length).all (p j)

-- The start times in `T` meet the bound, the stage order and the machine conflicts.
private def timetable (i : MultipurposeFlowShopThreeJobsInstance) (T : List (List ℕ)) : Bool :=
  ops i fun j s =>
    let a := entry T j s
    let b := a + entry i.2.2.1 j s
    decide (b ≤ i.2.2.2) && (!decide (s + 1 < i.2.1.length) || decide (b ≤ entry T j (s + 1))) &&
      ops i fun k t =>
        let c := entry T k t
        let d := c + entry i.2.2.1 k t
        decide (j = k ∧ s = t) ||
          (!((i.2.1.getD s []).any fun q => decide (q ∈ i.2.1.getD t [])) ||
            ((decide (b ≤ a) || decide (d ≤ c)) || (decide (b ≤ c) || decide (d ≤ a))))

private def check (z : MultipurposeFlowShopThreeJobsInstance × List (List ℕ)) : Bool :=
  shape z.1 && timetable z.1 z.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyRaw_check : PolyRaw check := by
  unfold check shape timetable ops entry
  fun_prop

/-! ### Soundness and completeness of the check -/

private theorem shape_iff {i : MultipurposeFlowShopThreeJobsInstance} :
    shape i = true ↔ WellFormed i := by
  have hd (M N : List ℕ) : M.toFinset ≠ N.toFinset ↔ (∃ k ∈ M, k ∉ N) ∨ ∃ k ∈ N, k ∉ M := by
    rw [Ne, Finset.Subset.antisymm_iff, not_and_or]
    simp [Finset.not_subset]
  simp [shape, WellFormed, MultipurposeFlowShopThreeJobs.WellFormed, StagesWellFormed, List.Nodup,
    List.pairwise_map, hd, and_assoc]

-- For the start times `σ` that a table `T` holds, the check of `T` says that `σ` is a schedule
-- meeting the bound.
private theorem timetable_iff {i : MultipurposeFlowShopThreeJobsInstance} {T : List (List ℕ)}
    {σ : Job i → Stage i → ℕ} (h : ∀ (j : Job i) (s : Stage i), entry T j s = σ j s) :
    timetable i T = true ↔ IsMPTFlowShopSchedule i.2.1 (processingTime i) σ ∧
      ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2 := by
  have hops (p : ℕ → ℕ → Bool) : ops i p = true ↔ ∀ (j : Job i) (s : Stage i), p j s = true := by
    simp [ops, Fin.forall_iff]
  have hp (j : Job i) (s : Stage i) : entry i.2.2.1 j s = processingTime i j s := by
    rw [entry, List.getD_eq_get]
    rfl
  have hnext (j : Job i) (s : Stage i) (hs : s.val + 1 < i.2.1.length) :
      entry T j (s + 1) = σ j ⟨s + 1, hs⟩ := h j ⟨s + 1, hs⟩
  simp only [timetable, hops, h, hp, List.getD_eq_get, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_false,
    ← disjoint_Ico_iff, IsMPTFlowShopSchedule, completionTime, Finset.sup_le_iff, Fin.val_inj]
  constructor
  · intro H
    refine ⟨⟨fun j s hs => hnext j s hs ▸ (H j s).1.2.resolve_left (not_not.mpr hs),
      fun j s k t hne ⟨q, hq, hq'⟩ => ?_⟩, fun j s _ => (H j s).1.1⟩
    exact (((H j s).2 k t).resolve_left fun he => hne (Prod.ext he.1 he.2)).resolve_left
      fun hn => hn q hq hq'
  · rintro ⟨⟨hch, hdj⟩, hK⟩ j s
    refine ⟨⟨hK j s (Finset.mem_univ s), ?_⟩, fun k t => ?_⟩
    · by_cases hs : s.val + 1 < i.2.1.length
      · exact .inr (hnext j s hs ▸ hch j s hs)
      · exact .inl hs
    · by_cases he : j = k ∧ s = t
      · exact .inl he
      by_cases hq : ∃ q, q ∈ i.2.1.get s ∧ q ∈ i.2.1.get t
      · exact .inr (.inr (hdj j s k t (fun h => he (Prod.mk.inj h)) hq))
      · exact .inr (.inl fun q hs ht => hq ⟨q, hs, ht⟩)

private theorem sound (i : MultipurposeFlowShopThreeJobsInstance) (T : List (List ℕ))
    (h : check (i, T) = true) : WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i := by
  rw [check, Bool.and_eq_true] at h
  exact ⟨shape_iff.mp h.1, fun j s => entry T j s, (timetable_iff fun _ _ => rfl).mp h.2⟩

open PolyRaw Polynomial in
-- A yes-instance has an accepted certificate of encoded length at most `3 (2 N (2 N + 1) + 1)`,
-- where `N` is the length of the encoding of the instance.
private theorem complete (i : MultipurposeFlowShopThreeJobsInstance)
    (h : WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i) :
    ∃ T, check (i, T) = true ∧ (bitEncode T).length ≤
      (C 3 * (C 2 * (X * (C 2 * X + 1)) + 1) : ℕ[X]).eval (bitEncode i).length := by
  obtain ⟨hw, σ, hs, hK⟩ := h
  refine ⟨List.ofFn fun j => List.ofFn (σ j), ?_, ?_⟩
  · rw [check, Bool.and_eq_true]
    refine ⟨shape_iff.mpr hw, (timetable_iff fun j s => ?_).mpr ⟨hs, hK⟩⟩
    simp [entry, List.getD_eq_getElem?_getD]
  · have hN := length_encode_prod i
    have hμ := length_encode_prod i.2
    have hP := length_encode_prod i.2.2
    have hr := length_le_encode_list i.2.1
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_one]
    refine (length_encode_list_le _ _ (List.forall_mem_ofFn_iff.mpr fun j =>
      (length_encode_list_le _ (bitEncode i).length
        (List.forall_mem_ofFn_iff.mpr fun s => ?_)).trans
        (Nat.mul_le_mul_right _ ?_))).trans_eq (by rw [List.length_ofFn, hw.1.2.1])
    · have := length_encode_nat_mono ((Nat.le_add_right _ _).trans ((Finset.le_sup
        (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hK j)))
      omega
    · rw [List.length_ofFn]
      omega

/-! ### Membership -/

/-- **MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopThreeJobs_mem_NP :
    multiprocessorTaskFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  have lc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have ld := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod lc (polyCanonical_prod lc polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod ld (polyDecodable_prod ld polyDecodable_nat)))
    lc ld (fun x => ?_) polyRaw_check sound _ complete
  cases h : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x <;>
    simp [multiprocessorTaskFlowShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
