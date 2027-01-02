/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-processor open-shop scheduling belongs to NP

The verifier checks for three processors, three tasks per job and a positive deadline. It
matches one certificate row to each job in input order. Strictly increasing tags distinguish
even identical jobs. Each row gives three pairs of start and finish times. Each finish must
be the start plus the task length and must meet the deadline.

Within a job, the half-open task intervals must be disjoint, allowing empty intervals. On each
processor, starts must be distinct even for tasks of duration zero, and the earlier task must
finish by the later start.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling

open BitstringEncoding
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open OpenShopScheduling (OpenShopSchedulingInstance OpenShopSchedulingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × List Slot

private def slot (r : Row) (p : ℕ) := r.2.getD p (0, 0)

private def Fits (d : ℕ) (job : List ℕ) (r : Row) : Prop :=
  job.length = 3 ∧ r.2.length = 3 ∧
  (∀ p : Fin 3, (slot r p).1 + job.getD p.val 0 = (slot r p).2 ∧ (slot r p).2 ≤ d) ∧
  ∀ p q : Fin 3, p ≠ q → Disjoint (Set.Ico (slot r p).1 (slot r p).2)
    (Set.Ico (slot r q).1 (slot r q).2)

private def Compatible (a b : Row) : Prop :=
  a.1 ≠ b.1 → ∀ p : Fin 3, (slot a p).1 ≠ (slot b p).1 ∧
    ((slot a p).1 < (slot b p).1 → (slot a p).2 ≤ (slot b p).1)

private def Valid (jobs : List (List ℕ)) (d : ℕ) (rs : List Row) : Prop :=
  0 < d ∧ List.Forall₂ (Fits d) jobs rs ∧ rs.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ a ∈ rs, ∀ b ∈ rs, Compatible a b

private def record (jobs : List (List ℕ)) (d : ℕ) (σ : Fin 3 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) : Row :=
  (j.val, List.ofFn fun p => (σ p j, σ p j + taskLength (3, jobs, d) p j))

private theorem slot_record (jobs : List (List ℕ)) (d : ℕ) (σ : Fin 3 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) (p : Fin 3) :
    slot (record jobs d σ j) p = (σ p j, σ p j + taskLength (3, jobs, d) p j) := by
  unfold slot record
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {jobs : List (List ℕ)} {d : ℕ} {σ : Fin 3 → Fin jobs.length → ℕ}
    (hw : WellFormed (3, jobs, d)) (hs : IsOpenShopSchedule (3, jobs, d) σ) :
    Valid jobs d (List.ofFn (record jobs d σ)) := by
  refine ⟨hw.1.2.2, List.forall₂_iff_get.mpr ⟨by simp, ?_⟩,
    List.pairwise_ofFn.mpr (fun _ _ h => h), ?_⟩
  · intro i hi hi'
    rw [List.get_ofFn]
    let j : Fin jobs.length := ⟨i, hi⟩
    refine ⟨hw.1.2.1 _ (List.get_mem ..), by simp [record], ?_, ?_⟩
    · intro p
      rw [slot_record]
      exact ⟨rfl, hs.2.2.2 p j⟩
    · intro p q hpq
      rw [slot_record, slot_record]
      exact hs.2.2.1 j p q hpq
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    intro h p
    rw [slot_record, slot_record]
    exact ⟨fun he => h (congrArg Fin.val (hs.1 p he)), hs.2.1 p k j⟩

private theorem sound {jobs : List (List ℕ)} {d : ℕ} {rs : List Row} (hv : Valid jobs d rs) :
    WellFormed (3, jobs, d) ∧ OpenShopSchedulingFeasible (3, jobs, d) := by
  obtain ⟨hd, hf, ht, hc⟩ := hv
  let row := fun j : Fin jobs.length => rs.get (j.cast hf.length_eq)
  have fits (j : Fin jobs.length) : Fits d (jobs.get j) (row j) := hf.get j.isLt _
  have pair (j k : Fin jobs.length) (hne : j ≠ k) : (row j).1 ≠ (row k).1 := by
    have inc (u v : Fin jobs.length) (h : u < v) : (row u).1 < (row v).1 :=
      List.pairwise_iff_get.mp ht (u.cast hf.length_eq) (v.cast hf.length_eq) h
    rcases lt_or_gt_of_ne hne with h | h
    · exact (inc _ _ h).ne
    · exact (inc _ _ h).ne'
  have mach (j k : Fin jobs.length) (hne : j ≠ k) :=
    hc (row j) (List.get_mem ..) (row k) (List.get_mem ..) (pair j k hne)
  let σ := fun (p : Fin 3) (j : Fin jobs.length) => (slot (row j) p).1
  have finish (p : Fin 3) (j : Fin jobs.length) :
      σ p j + taskLength (3, jobs, d) p j = (slot (row j) p).2 := (fits j).2.2.1 p |>.1
  refine ⟨⟨⟨Nat.zero_lt_succ 2, ?_, hd⟩, rfl⟩, σ, ?_, ?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
    exact (fits j).1
  · intro p j k h
    exact by_contra fun hne => (mach j k hne p).1 h
  · intro p j k h
    rw [finish]
    exact (mach k j (fun e => h.ne (congrArg (σ p) e)) p).2 h
  · intro j p q h
    rw [finish, finish]
    exact (fits j).2.2.2 p q h
  · intro p j
    rw [finish]
    exact ((fits j).2.2.1 p).2

/-! ## Checking a decoded schedule -/

private def rowCheck (d : ℕ) (job : List ℕ) (r : Row) : Bool :=
  decide (job.length = 3) && decide (r.2.length = 3) &&
    ((List.range 3).all fun p =>
      decide ((slot r p).1 + job.getD p 0 = (slot r p).2) && decide ((slot r p).2 ≤ d)) &&
    (List.range 3).all fun p => (List.range 3).all fun q =>
      decide (p = q) || decide (min (slot r p).2 (slot r q).2 ≤ max (slot r p).1 (slot r q).1)

private def pairCheck (a b : Row) : Bool :=
  decide (a.1 = b.1) || (List.range 3).all fun p =>
    !decide ((slot a p).1 = (slot b p).1) &&
      (!decide ((slot a p).1 < (slot b p).1) || decide ((slot a p).2 ≤ (slot b p).1))

private def check (z : OpenShopSchedulingInstance × List Row) : Bool :=
  let jobs := z.1.2.1
  let d := z.1.2.2
  let rs := z.2
  decide (z.1.1 = 3) && decide (0 < d) && decide (jobs.length = rs.length) &&
    ((jobs.zip rs).all fun jr => rowCheck d jr.1 jr.2) &&
    decide (rs.Pairwise fun a b => a.1 < b.1) && rs.all fun a => rs.all (pairCheck a)

private theorem check_iff (m : ℕ) (jobs : List (List ℕ)) (d : ℕ) (rs : List Row) :
    check ((m, jobs, d), rs) = true ↔ m = 3 ∧ Valid jobs d rs := by
  simp only [check, rowCheck, pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Prod.forall,
    Valid, List.forall₂_iff_zip, Fits, Compatible, Fin.forall_iff, ne_eq, Fin.mk.injEq,
    Set.Ico_disjoint_Ico, Classical.or_iff_not_imp_left, not_not, and_assoc]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  have hzip : PolyRaw (fun z : OpenShopSchedulingInstance × List Row => z.1.2.1.zip z.2) :=
    (PolyRaw.pair (by fun_prop) PolyRaw.snd).comp PolyRaw.zip
  have htags : PolyRaw (fun z : OpenShopSchedulingInstance × List Row =>
      decide (z.2.Pairwise fun a b => a.1 < b.1)) := by
    refine (PolyRaw.listPairwise (h := fun z : OpenShopSchedulingInstance × List Row => z.2)
      (R := fun _ a b => decide (a.1 < b.1)) PolyRaw.snd (by fun_prop)).congr fun z => ?_
    simp only [decide_eq_true_eq]
  unfold check rowCheck pairCheck slot
  simp only [min_def, max_def]
  fun_prop

/-! ## Polynomial certificate size -/

private theorem short {jobs : List (List ℕ)} {d : ℕ} {σ : Fin 3 → Fin jobs.length → ℕ}
    (hs : IsOpenShopSchedule (3, jobs, d) σ) :
    (bitEncode (List.ofFn (record jobs d σ))).length ≤
      let n := (bitEncode (3, jobs, d)).length
      n * (40 * n + 21) := by
  let n := (bitEncode (3, jobs, d)).length
  have hrest := PolyRaw.length_encode_snd_le (3, jobs, d)
  have hj : jobs.length ≤ n := (PolyRaw.length_le_encode_list jobs).trans
    ((PolyRaw.length_encode_fst_le (jobs, d)).trans hrest)
  have hd : (bitEncode d).length ≤ n := (PolyRaw.length_encode_snd_le (jobs, d)).trans hrest
  -- Each constructed row has a framed tag and three framed pairs of times at most d.
  refine (PolyRaw.length_encode_list_le _ (20 * n + 10) ?_).trans ?_
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have htag : j.val.size ≤ n := Nat.size_le.mpr
      (lt_trans (j.isLt.trans_le hj) Nat.lt_two_pow_self)
    let times := fun p : Fin 3 => (σ p j, σ p j + taskLength (3, jobs, d) p j)
    have htimes : (bitEncode (List.ofFn times)).length ≤ 3 * (2 * (3 * n + 1) + 1) := by
      refine (PolyRaw.length_encode_list_le _ (3 * n + 1) ?_).trans (by rw [List.length_ofFn])
      intro t ht
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      have he := (PolyRaw.length_encode_nat_mono (hs.2.2.2 p j)).trans hd
      have hb := (PolyRaw.length_encode_nat_mono (Nat.le_add_right (σ p j)
        (taskLength (3, jobs, d) p j))).trans he
      simp only [times, PolyRaw.length_encode_prod]
      omega
    change (bitEncode (j.val, List.ofFn times)).length ≤ _
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hj (by omega)

/-- **THREE-PROCESSOR OPEN-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeProcessorOpenShopScheduling_mem_NP :
    threeProcessorOpenShopSchedulingDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have e := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ OpenShopSchedulingFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_list c)) c))
    (polyDecodable_prod e (polyDecodable_prod (polyDecodable_list (polyDecodable_list e)) e))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_list (polyCanonical_prod c c))))
    (polyDecodable_list (polyDecodable_prod e (polyDecodable_list (polyDecodable_prod e e))))
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 40 * Polynomial.X + Polynomial.C 21)) ?_
  · intro x
    cases hx : bitDecode (α := OpenShopSchedulingInstance) x <;>
      simp [threeProcessorOpenShopSchedulingDec, hx]
  · rintro ⟨m, jobs, d⟩ rs h
    obtain ⟨rfl, hv⟩ := (check_iff m jobs d rs).mp h
    exact sound hv
  · rintro ⟨m, jobs, d⟩ ⟨hw, σ, hs⟩
    obtain rfl : m = 3 := hw.2
    exact ⟨List.ofFn (record jobs d σ), (check_iff ..).mpr ⟨rfl, complete hw hs⟩,
      by simpa using short hs⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling
