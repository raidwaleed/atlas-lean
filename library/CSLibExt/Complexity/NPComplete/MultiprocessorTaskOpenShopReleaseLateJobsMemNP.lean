/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.EquivFin

/-!
# NP membership for the unit-time MPT open shop with release dates and late jobs

The verifier checks well-formedness and enumerates job and stage positions from the
instance. A ticket below the late-job budget marks a job for postponement. The verifier
checks that these tickets are distinct and that the remaining jobs have conflict-free
unit slots starting at or after release and before their due dates. If the checks pass,
postponed operations can run serially once all release and due dates have been reached.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

private abbrev Shop := MultiprocessorTaskOpenShopReleaseLateJobsInstance

-- A ticket at least K means the job must finish on time. Missing tickets and slots
-- default to zero, subject to the same checks.
private abbrev Plan := List ℕ × List (List ℕ)

private def over {α : Type} (xs : List α) (p : ℕ → Bool) := (List.range xs.length).all p

private def ticket (w : Plan) (j : ℕ) := w.1.getD j 0

private def slot (w : Plan) (j s : ℕ) := (w.2.getD j []).getD s 0

private def sameMachines (a b : List ℕ) :=
  (a.all fun m => decide (m ∈ b)) && (b.all fun m => decide (m ∈ a))

private def shape (i : Shop) :=
  decide (0 < i.2.1.length) && (i.2.1.all fun M => M.all fun k => decide (k < i.1)) &&
  (over i.2.1 fun s => over i.2.1 fun t =>
    !sameMachines (i.2.1.getD s []) (i.2.1.getD t []) || decide (s = t)) &&
  i.2.2.1.all fun row => decide (row.1.length = i.2.1.length) && row.1.all fun p => decide (p = 1)

private def reserved (i : Shop) (w : Plan) (j : ℕ) := decide (ticket w j < i.2.2.2)

private def budget (i : Shop) (w : Plan) :=
  over i.2.2.1 fun j => !reserved i w j || over i.2.2.1 fun k =>
    !decide (ticket w j = ticket w k) || decide (j = k)

private def timely (i : Shop) (w : Plan) :=
  over i.2.2.1 fun j => reserved i w j || over i.2.1 fun s =>
    decide ((i.2.2.1.getD j default).2.1 ≤ slot w j s) &&
      decide (slot w j s < (i.2.2.1.getD j default).2.2)

private def compatible (i : Shop) (w : Plan) :=
  over i.2.2.1 fun j => reserved i w j || over i.2.2.1 fun k => reserved i w k ||
  over i.2.1 fun s => over i.2.1 fun t =>
    !decide (slot w j s = slot w k t) ||
      ((!decide (j = k) || decide (s = t)) &&
        (!(i.2.1.getD s []).any (fun m => decide (m ∈ i.2.1.getD t [])) || decide (j = k)))

private def accepts (i : Shop) (w : Plan) :=
  shape i && budget i w && timely i w && compatible i w

attribute [local fun_prop] PolyRaw.le

private theorem testsAccepts : PolyRaw (fun q : Shop × Plan => accepts q.1 q.2) := by
  unfold accepts shape sameMachines budget timely compatible reserved ticket slot over
  fun_prop

/-! ### Interpreting a certificate -/

private abbrev Job (i : Shop) := Fin i.2.2.1.length
private abbrev Stage (i : Shop) := Fin i.2.1.length

private def valid (i : Shop) (a : Job i → ℕ) (u : Job i → Stage i → ℕ) :=
  (∀ j, a j < i.2.2.2 → ∀ k, a j = a k → j = k) ∧
  (∀ j, ¬ a j < i.2.2.2 → ∀ s, releaseDate i j ≤ u j s ∧ u j s < dueDate i j) ∧
  ∀ j, ¬ a j < i.2.2.2 → ∀ k, ¬ a k < i.2.2.2 → ∀ s t,
    u j s = u k t → (j = k → s = t) ∧ ((∃ m, m ∈ i.2.1.get s ∧ m ∈ i.2.1.get t) → j = k)

private theorem over_iff {α : Type} {xs : List α} {p : ℕ → Bool} :
    over xs p = true ↔ ∀ j : Fin xs.length, p j = true := by
  simp only [over, List.all_eq_true, List.mem_range, Fin.forall_iff]

private theorem shape_iff {i : Shop} : shape i = true ↔ WellFormed i := by
  have he (a b : List ℕ) : sameMachines a b = true ↔ a.toFinset = b.toFinset := by
    simp only [sameMachines, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    simp only [le_antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  have hn : (i.2.1.map List.toFinset).Nodup ↔
      ∀ s t : Stage i, (i.2.1.get s).toFinset = (i.2.1.get t).toFinset → s = t := by
    rw [List.nodup_iff_injective_getElem]
    simp only [Function.Injective, Stage, Fin.forall_iff, List.length_map, List.getElem_map,
      List.get_eq_getElem, Fin.mk.injEq]
  simp only [shape, over_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, or_iff_not_imp_left, not_not, he, List.all_eq_true, decide_eq_true_eq,
    List.getD_eq_get, Fin.val_inj, WellFormed, StagesWellFormed, UnitJobs, hn,
    List.length_pos_iff, List.forall_mem_map, and_assoc]

private theorem accepts_iff {i : Shop} {w : Plan} :
    accepts i w = true ↔ WellFormed i ∧ valid i (fun j => ticket w j) (fun j s => slot w j s) := by
  simp only [accepts, shape_iff, budget, timely, compatible, reserved, over_iff, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, or_iff_not_imp_left, not_not,
    List.any_eq_true, decide_eq_true_eq, List.getD_eq_get, Fin.val_inj, valid,
    releaseDate, dueDate, and_assoc]

private theorem sound {i : Shop} {a : Job i → ℕ} {u : Job i → Stage i → ℕ} (hv : valid i a u) :
    MultiprocessorTaskOpenShopReleaseLateJobsFeasible i := by
  classical
  obtain ⟨ha, hu, hc⟩ := hv
  let b := Finset.univ.sup fun j => max (releaseDate i j) (dueDate i j)
  have hb (j : Job i) : max (releaseDate i j) (dueDate i j) ≤ b :=
    Finset.le_sup (f := fun j => max (releaseDate i j) (dueDate i j)) (Finset.mem_univ j)
  let e := Fintype.equivFin (Job i × Stage i)
  let σ (j : Job i) (s : Stage i) := if a j < i.2.2.2 then b + (e (j, s)).val else u j s
  have agree (j k : Job i) (s t : Stage i) (he : σ j s = σ k t) :
      (j = k → s = t) ∧ ((∃ m, m ∈ i.2.1.get s ∧ m ∈ i.2.1.get t) → j = k) := by
    dsimp only [σ] at he
    split at he <;> split at he
    · have h := e.injective (Fin.ext (Nat.add_left_cancel he))
      exact ⟨fun _ => (Prod.mk.inj h).2, fun _ => (Prod.mk.inj h).1⟩
    · rename_i _ hk
      have := (hu k hk t).2.trans_le ((le_max_right _ _).trans (hb k))
      omega
    · rename_i hj _
      have := (hu j hj s).2.trans_le ((le_max_right _ _).trans (hb j))
      omega
    · exact hc j ‹_› k ‹_› s t he
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j s t h
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    exact fun he => h ((agree j j s t he).1 rfl)
  · intro j s k t h hm
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro he
    obtain ⟨hs, hj⟩ := agree j k s t he
    exact h (Prod.ext (hj hm) (hs (hj hm)))
  · intro j s
    dsimp only [σ]
    split
    · exact ((le_max_left _ _).trans (hb j)).trans (Nat.le_add_right _ _)
    · exact (hu j ‹_› s).1
  · have late (j : Job i) (hj : dueDate i j < completionTime (fun _ _ => 1) σ j) :
        a j < i.2.2.2 := by
      by_contra hn
      apply not_le.mpr hj
      apply Finset.sup_le
      intro s _
      simpa only [σ, hn, ↓reduceIte] using Nat.succ_le_of_lt (hu j hn s).2
    rw [← Finset.card_range i.2.2.2]
    exact Finset.card_le_card_of_injOn a
      (fun j hj => Finset.mem_range.mpr (late j (Finset.mem_filter.mp hj).2))
      (fun j hj k _ => ha j (late j (Finset.mem_filter.mp hj).2) k)

private def plan (i : Shop) (a : Job i → ℕ) (u : Job i → Stage i → ℕ) : Plan :=
  (List.ofFn a, List.ofFn fun j => List.ofFn (u j))

private theorem plan_accepted {i : Shop} (hw : WellFormed i) {a : Job i → ℕ}
    {u : Job i → Stage i → ℕ} (hv : valid i a u) : accepts i (plan i a u) = true := by
  rw [accepts_iff]
  have lookup {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) (d : α) :
      (List.ofFn f).getD j d = f j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simpa only [ticket, slot, plan, lookup] using And.intro hw hv

private theorem complete {i : Shop} (hf : MultiprocessorTaskOpenShopReleaseLateJobsFeasible i) :
    ∃ (a : Job i → ℕ) (u : Job i → Stage i → ℕ), valid i a u ∧
      (∀ j, a j ≤ i.2.2.2) ∧ ∀ j s, u j s ≤ dueDate i j := by
  classical
  obtain ⟨σ, hs, hr, hk⟩ := hf
  let L := Finset.univ.filter fun j => dueDate i j < completionTime (fun _ _ => 1) σ j
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥L ≤ Fintype.card (Fin i.2.2.2) by simpa only [Fintype.card_coe,
      Fintype.card_fin] using hk)
  let a (j : Job i) := if hj : j ∈ L then (e ⟨j, hj⟩).val else i.2.2.2
  let u (j : Job i) (s : Stage i) := if j ∈ L then 0 else σ j s
  have ha (j : Job i) : a j < i.2.2.2 ↔ j ∈ L := by
    by_cases h : j ∈ L <;> simp [a, h]
  have onTime (j : Job i) (hj : j ∉ L) (s : Stage i) : σ j s < dueDate i j := by
    have he : completionTime (fun _ _ => 1) σ j ≤ dueDate i j := by
      simpa [L] using hj
    exact (Finset.sup_le_iff.mp he) s (Finset.mem_univ s)
  refine ⟨a, u, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj k he
    have hj' := (ha j).mp hj
    have hk' := (ha k).mp (he ▸ hj)
    simp only [a, hj', hk', ↓reduceDIte] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  · intro j hj s
    have h := mt (ha j).mpr hj
    simpa [u, h] using And.intro (hr j s) (onTime j h s)
  · intro j hj k hk' s t he
    simp only [u, mt (ha j).mpr hj, mt (ha k).mpr hk', ↓reduceIte] at he
    constructor
    · rintro rfl
      by_contra hne
      have h := hs.1 j s t hne
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
      exact h he
    · intro hm
      by_contra hne
      have h := hs.2 j s k t (fun h => hne (Prod.mk.inj h).1) hm
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
      exact h he
  · intro j
    dsimp only [a]
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    · exact le_rfl
  · intro j s
    dsimp only [u]
    split
    · exact Nat.zero_le _
    · exact (onTime j ‹_› s).le

/-! ### Bounding the length in bits -/

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X
  let row := n * (2 * n + 1)
  2 * row + 1 + n * (2 * row + 1)

open PolyRaw in
private theorem plan_length {i : Shop} {a : Job i → ℕ} {u : Job i → Stage i → ℕ}
    (ha : ∀ j, a j ≤ i.2.2.2) (hu : ∀ j s, u j s ≤ dueDate i j) :
    (bitEncode (plan i a u)).length ≤ bound.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  let row := n * (2 * n + 1)
  have h := (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hj := (length_encode_fst_le i.2.2).trans h
  have hk := (length_encode_snd_le i.2.2).trans h
  have hs := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have jobs : i.2.2.1.length ≤ n := (length_le_encode_list _).trans hj
  have stages : i.2.1.length ≤ n := (length_le_encode_list _).trans hs
  have ht : (bitEncode (List.ofFn a)).length ≤ row := by
    refine (length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ (by simpa using jobs))
    rw [List.forall_mem_ofFn_iff]
    exact fun j => (length_encode_nat_mono (ha j)).trans hk
  have hr : (bitEncode (List.ofFn fun j => List.ofFn (u j))).length ≤ n * (2 * row + 1) := by
    refine (length_encode_list_le _ row ?_).trans (Nat.mul_le_mul_right _ (by simpa using jobs))
    rw [List.forall_mem_ofFn_iff]
    intro j
    refine (length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ (by simpa using stages))
    rw [List.forall_mem_ofFn_iff]
    have hd := (length_encode_mem_le (List.get_mem i.2.2.1 j)).trans hj
    exact fun s => (length_encode_nat_mono (hu j s)).trans
      ((length_encode_snd_le _).trans ((length_encode_snd_le _).trans hd))
  rw [length_encode_prod]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) 1) hr

/-- **`OMPT|r_i; p_ij = 1|∑ U_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopReleaseLateJobs_mem_NP :
    multiprocessorTaskOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyCanonical Shop := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hi' : PolyDecodable Shop := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyCanonical Plan :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hc' : PolyDecodable Plan :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  refine mem_NP_of_polyRaw hi hi' hc hc'
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopReleaseLateJobsFeasible i)
    (fun x => ?_) testsAccepts (fun i w hw => ?_) bound (fun i hg => ?_)
  · cases hx : bitDecode (α := Shop) x <;> simp [multiprocessorTaskOpenShopReleaseLateJobsDec, hx]
  · obtain ⟨hf, hv⟩ := accepts_iff.mp hw
    exact ⟨hf, sound hv⟩
  · obtain ⟨a, u, hv, ha, hu⟩ := complete hg.2
    exact ⟨plan i a u, plan_accepted hg.1 hv, plan_length ha hu⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
