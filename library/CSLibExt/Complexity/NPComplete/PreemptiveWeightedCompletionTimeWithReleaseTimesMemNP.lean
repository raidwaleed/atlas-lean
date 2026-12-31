/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# Preemptive weighted completion time with release times belongs to NP

The certificate gives a deadline for each listed job. For each release and deadline, the
verifier checks that the jobs whose windows lie inside that interval can fit by total length.
Hall's theorem turns those tests into a schedule: each unit of work needs a distinct slot in
its window. A gap in a union of windows splits the Hall inequality into two smaller ones.
Only the proof uses individual units; the check sums binary numbers over the listed jobs. It is a
polynomial-time Boolean check on the decoded instance and the list of deadlines, so membership in NP
follows from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

open WeightedCompletionTimeWithReleaseTimes
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Finset

private abbrev Inst := WeightedCompletionTimeWithReleaseTimesInstance

private def Valid (i : Inst) (d : Task i → ℕ) : Prop :=
  (∀ t, releaseTime i t < d t) ∧
  (∀ s t, releaseTime i s ≤ d t → releaseTime i s +
    (∑ j, if releaseTime i s ≤ releaseTime i j ∧ d j ≤ d t then taskLength i j else 0) ≤ d t) ∧
  ∑ t, weight i t * d t ≤ i.2

private theorem actual_valid {i : Inst} (hw : WellFormed i) {S : Task i → Finset ℕ}
    (hs : IsPreemptiveOneProcessorSchedule (taskLength i) S)
    (hr : ∀ t, ∀ u ∈ S t, releaseTime i t ≤ u)
    (hc : ∑ t, weight i t * completionTime S t ≤ i.2) : Valid i (completionTime S) := by
  have ht (j) (u) (hu : u ∈ S j) : u < completionTime S j :=
    Nat.lt_succ_of_le (le_sup (f := id) hu)
  refine ⟨fun j => ?_, fun s t hst => ?_, hc⟩
  · have hp : 0 < (S j).card := (hs.1 j).symm ▸ (hw.1 _ (List.get_mem i.1 j)).1
    obtain ⟨u, hu⟩ := card_pos.mp hp
    exact lt_of_le_of_lt (hr j u hu) (ht j u hu)
  · let F := univ.filter fun j => releaseTime i s ≤ releaseTime i j ∧
      completionTime S j ≤ completionTime S t
    have hsub : F.biUnion S ⊆ Ico (releaseTime i s) (completionTime S t) := by
      intro u hu
      obtain ⟨j, hj, hu⟩ := mem_biUnion.mp hu
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hj
      exact mem_Ico.mpr ⟨h₁.trans (hr j u hu), (ht j u hu).trans_le h₂⟩
    have h := card_le_card hsub
    rw [card_biUnion (fun _ _ _ _ hne => hs.2 hne), Nat.card_Ico] at h
    simp only [hs.1, F, sum_filter] at h
    exact (Nat.add_le_add_left h _).trans (Nat.add_sub_of_le hst).le

private abbrev UnitOf (i : Inst) := Σ t : Task i, Fin (taskLength i t)

-- Prove the Hall inequalities by cutting at an uncovered slot, if one exists.
private theorem enough_slots {i : Inst} {d : Task i → ℕ} (hd : Valid i d)
    (s : Finset (UnitOf i)) :
    s.card ≤ (s.biUnion fun u => Ico (releaseTime i u.1) (d u.1)).card := by
  let r (u : UnitOf i) := releaseTime i u.1
  let e (u : UnitOf i) := d u.1
  let W (u : UnitOf i) := Ico (r u) (e u)
  change s.card ≤ (s.biUnion W).card
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain h | h := s.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨a, ha, hmin⟩ := exists_min_image s r h
    obtain ⟨b, hb, hmax⟩ := exists_max_image s e h
    by_cases full : Ico (r a) (e b) ⊆ s.biUnion W
    · let F := univ.filter fun j => r a ≤ releaseTime i j ∧ d j ≤ e b
      have hsub : s ⊆ F.sigma (fun j => (univ : Finset (Fin (taskLength i j)))) := by
        intro u hu
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmin u hu, hmax u hu⟩, mem_univ _⟩
      refine (card_le_card hsub).trans (le_trans ?_ (card_le_card full))
      have hab : r a ≤ e b := (hmin b hb).trans (hd.1 b.1).le
      have hc := hd.2.1 a.1 b.1 hab
      simp only [card_sigma, card_univ, Fintype.card_fin, F, sum_filter, Nat.card_Ico, r, e]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hc)
    obtain ⟨k, hk, hgap⟩ := not_subset.mp full
    obtain ⟨hak, hkb⟩ := mem_Ico.mp hk
    have left (u) (hu : u ∈ s) (huk : r u ≤ k) : e u ≤ k :=
      le_of_not_gt fun hku => hgap (mem_biUnion.mpr ⟨u, hu, mem_Ico.mpr ⟨huk, hku⟩⟩)
    let P (u : UnitOf i) := r u ≤ k
    have hl := ih (s.filter P) (filter_ssubset.mpr ⟨b, hb, fun h => hkb.not_ge (left b hb h)⟩)
    have hr := ih (s.filter fun u => ¬P u) (filter_ssubset.mpr ⟨a, ha, not_not.mpr hak⟩)
    have hdis : Disjoint ((s.filter P).biUnion W) ((s.filter fun u => ¬P u).biUnion W) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨u, hu, hux⟩ := mem_biUnion.mp hx
      obtain ⟨v, hv, hvx⟩ := mem_biUnion.mp hy
      obtain ⟨hu, hp⟩ := mem_filter.mp hu
      exact (mem_filter.mp hv).2 ((mem_Ico.mp hvx).1.trans
        ((mem_Ico.mp hux).2.le.trans (left u hu hp)))
    have hle := Nat.add_le_add hl hr
    rw [card_filter_add_card_filter_not, ← card_union_of_disjoint hdis] at hle
    exact hle.trans (card_le_card (union_subset
      (biUnion_subset_biUnion_of_subset_left W (filter_subset _ _))
      (biUnion_subset_biUnion_of_subset_left W (filter_subset _ _))))

private theorem feasible_of_valid {i : Inst} {d : Task i → ℕ} (hd : Valid i d) :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨f, hf, hw⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp (enough_slots hd)
  let S (t : Task i) := univ.image fun k : Fin (taskLength i t) => f ⟨t, k⟩
  have bounds (t) (u) (hu : u ∈ S t) : releaseTime i t ≤ u ∧ u < d t := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hu
    exact mem_Ico.mp (hw ⟨t, k⟩)
  refine ⟨S, ⟨fun t => ?_, fun t t' hne => ?_⟩, fun t u hu => (bounds t u hu).1,
    le_trans (sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_) hd.2.2⟩
  · have hinj : Function.Injective fun k : Fin (taskLength i t) => f ⟨t, k⟩ := by
      intro k l h
      simpa using hf h
    simp [S, card_image_of_injective _ hinj]
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    obtain ⟨l, -, he⟩ := mem_image.mp hy
    exact hne (congrArg Sigma.fst (hf he).symm)
  · have hle : (S t).sup id ≤ d t - 1 :=
      Finset.sup_le fun u hu => Nat.le_sub_one_of_lt (bounds t u hu).2
    have := hd.1 t
    unfold completionTime
    omega

/-! ### The check on decoded instances -/

/-- The check of a list `ds` of deadlines against a decoded instance `i`. It asks for one deadline
per listed job, a positive bound, a positive length and weight for each job and a deadline after its
release, and that, for each release `a` and deadline `b` with `a ≤ b`, the total length of the jobs
with release at least `a` and deadline at most `b` is at most `b - a`. Last, the sum of the weights
times the deadlines is at most the bound. -/
private def check (i : Inst) (ds : List ℕ) : Bool :=
  let z := i.1.zip ds
  decide (i.1.length = ds.length) && decide (0 < i.2) &&
    z.all (fun p => decide ((0 < p.1.1 ∧ 0 < p.1.2.2) ∧ p.1.2.1 < p.2)) &&
    z.all (fun p => z.all fun q => decide (q.2 < p.1.2.1) || decide (p.1.2.1 +
      (z.map fun j => if p.1.2.1 ≤ j.1.2.1 ∧ j.2 ≤ q.2 then j.1.1 else 0).sum ≤ q.2)) &&
    decide ((z.map fun p => p.1.2.2 * p.2).sum ≤ i.2)

attribute [local fun_prop] PolyRaw.zip PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw fun p : Inst × List ℕ => check p.1 p.2 := by
  unfold check
  fun_prop

private theorem check_ofFn {i : Inst} {d : Task i → ℕ} :
    check i (List.ofFn d) = true ↔ WellFormed i ∧ Valid i d := by
  have hz : i.1.zip (List.ofFn d) = List.ofFn fun t => (i.1.get t, d t) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp only [check, hz, List.length_ofFn, List.map_ofFn, List.sum_ofFn, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, List.forall_mem_ofFn_iff, decide_eq_true_eq,
    Function.comp_apply, or_iff_not_imp_left, not_lt, WellFormed, Valid, List.forall_mem_iff_get,
    releaseTime, taskLength, weight, forall_and]
  tauto

/-- For a well-formed instance `i` and deadlines `d` with `Valid i d`, the list of the deadlines has
encoded length at most `n * (2 * n + 1)`, where `n` is the encoded length of `i`. -/
private theorem length_ofFn_le {i : Inst} {d : Task i → ℕ} (hw : WellFormed i) (hd : Valid i d) :
    (bitEncode (List.ofFn d)).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun b hb => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    have hs := single_le_sum (f := fun j => weight i j * d j) (fun _ _ => Nat.zero_le _)
      (mem_univ t)
    exact (PolyRaw.length_encode_nat_mono ((Nat.le_mul_of_pos_left _
      (hw.1 _ (List.get_mem i.1 t)).2).trans (hs.trans hd.2.2))).trans
      (PolyRaw.length_encode_snd_le i)
  · rw [List.length_ofFn]
    exact (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)

/-- **PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem preemptiveWeightedCompletionTimeWithReleaseTimes_mem_NP :
    preemptiveWeightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))) hc)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) polyCheck (fun i ds h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, hx]
  · have hl : i.1.length = ds.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1
    have hds : List.ofFn (fun t => ds.get (Fin.cast hl t)) = ds :=
      (List.ofFn_congr hl _).trans (List.ofFn_get ds)
    rw [← hds] at h
    exact (check_ofFn.mp h).imp_right feasible_of_valid
  · rintro i ⟨hw, S, hs, hr, hk⟩
    have hv := actual_valid hw hs hr hk
    exact ⟨_, check_ofFn.mpr ⟨hw, hv⟩, (length_ofFn_le hw hv).trans (by simp)⟩

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
