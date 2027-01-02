/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for unbounded parallel batching with release dates and weighted late jobs

`unboundedParallelBatchingReleaseWeightedLateJobs_mem_NP` proves membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs

open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open MetaMathlibExt BitstringEncoding
open BoundedParallelBatchingReleaseCompletion (batchLength completion IsBatchSequence)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance Job proc release dueDate weight
    WellFormed)

private abbrev Instance := UnboundedParallelBatchingReleaseWeightedTardinessInstance
private abbrev JobData := ℕ × ℕ × ℕ × ℕ

-- A row gives the batch start, an upper bound on its completion, and a weight allowance.
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := List Row

private def fits (a : JobData) (r : Row) : Prop :=
  0 < a.1 ∧ a.2.1 ≤ r.1 ∧ r.1 + a.1 ≤ r.2.1 ∧
    (r.2.1 ≤ a.2.2.1 ∨ a.2.2.2 ≤ r.2.2)

private def compatible (r q : Row) : Prop :=
  (r.1 = q.1 → r.2.1 = q.2.1) ∧ (r.1 < q.1 → r.2.1 ≤ q.1)

private instance (a : JobData) (r : Row) : Decidable (fits a r) := by
  unfold fits
  infer_instance

private instance (r q : Row) : Decidable (compatible r q) := by
  unfold compatible
  infer_instance

private def Valid (i : Instance) (rs : Certificate) : Prop :=
  List.Forall₂ fits i.1 rs ∧ (∀ r ∈ rs, ∀ q ∈ rs, compatible r q) ∧
    (rs.map fun r => r.2.2).sum ≤ i.2

private def check (z : Instance × Certificate) : Bool :=
  decide (z.1.1.length = z.2.length) &&
    (z.1.1.zip z.2).all (fun p => decide (fits p.1 p.2)) &&
    z.2.all (fun r => z.2.all fun q => decide (compatible r q)) &&
    decide ((z.2.map fun r => r.2.2).sum ≤ z.1.2)

private theorem check_spec {i : Instance} {rs : Certificate} :
    check (i, rs) = true ↔ Valid i rs := by
  simp [check, Valid, List.forall₂_iff_zip, List.all_eq_true, Prod.forall, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [fits, compatible, Bool.decide_and, Bool.decide_or, decide_implies, dite_eq_ite]
  fun_prop

private theorem pairedFits {i : Instance} {f : Job i → Row} :
    List.Forall₂ fits i.1 (List.ofFn f) ↔ ∀ j, fits (i.1.get j) (f j) := by
  rw [List.forall₂_iff_get]
  simp [Fin.forall_iff]

private theorem batchLength_le {n : ℕ} {p B : Fin n → ℕ} {k d : ℕ}
    (h : ∀ j, B j = k → p j ≤ d) : batchLength p B k ≤ d := by
  unfold batchLength
  exact Finset.sup_le fun j hj => h j (Finset.mem_filter.mp hj).2

private theorem proc_le_batchLength {n : ℕ} (p B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

private theorem valid_sound {i : Instance} {rs : Certificate} (h : Valid i rs) :
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i := by
  obtain ⟨hf, hp, hk⟩ := h
  let f : Job i → Row := fun j => rs.get (Fin.cast hf.length_eq j)
  have hrows : List.ofFn f = rs := by
    apply List.ext_get (by simpa using hf.length_eq)
    intro j hj hr
    simp [f]
  have hfit := pairedFits.mp (hrows.symm ▸ hf)
  have hcompat (j k : Job i) : compatible (f j) (f k) := by
    apply hp
    · rw [← hrows]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    · rw [← hrows]
      exact List.mem_ofFn.mpr ⟨k, rfl⟩
  let B : Job i → ℕ := fun j => (f j).1
  have hfinish (j : Job i) : completion (proc i) B id j ≤ (f j).2.1 := by
    have hlen : batchLength (proc i) B (B j) ≤ (f j).2.1 - B j := by
      apply batchLength_le
      intro k he
      have he' : (f k).2.1 = (f j).2.1 := (hcompat k j).1 he
      have hk' := (hfit k).2.2.1
      change (f k).1 + (i.1.get k).1 ≤ (f k).2.1 at hk'
      change (f k).1 = (f j).1 at he
      change (i.1.get k).1 ≤ (f j).2.1 - (f j).1
      omega
    have hj := (hfit j).2.2.1
    change (f j).1 + (i.1.get j).1 ≤ (f j).2.1 at hj
    change (f j).1 + batchLength (proc i) B (B j) ≤ (f j).2.1
    change batchLength (proc i) B (B j) ≤ (f j).2.1 - (f j).1 at hlen
    omega
  refine ⟨?_, B, id, ?_, fun j => (hfit j).2.1, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (hfit j).1
  · intro j k he
    exact (hfinish j).trans ((hcompat j k).2 he)
  · rw [← hrows, List.map_ofFn, List.sum_ofFn] at hk
    apply le_trans _ hk
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter
            (fun j => dueDate i j < completion (proc i) B id j), (f j).2.2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hl := (Finset.mem_filter.mp hj).2.trans_le (hfinish j)
        exact (hfit j).2.2.2.resolve_left (Nat.not_le.mpr hl)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)

-- Count jobs in strictly earlier batches. This increases by at least one at each occupied batch.
private def rank {n : ℕ} (B : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => B j < k).card

private theorem rank_lt {n : ℕ} (B : Fin n → ℕ) {j k : Fin n} (h : B j < B k) :
    rank B (B j) < rank B (B k) := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans h
  · intro he
    have hm : j ∈ Finset.univ.filter (fun a => B a < B k) := by simp [h]
    rw [← he] at hm
    simp at hm

private def cap {n : ℕ} (B : Fin n → ℕ) (m : ℕ) (k : ℕ) : ℕ :=
  (rank B k + 1) * m

private theorem capped_sequence {i : Instance} {B : Job i → ℕ} {S : ℕ → ℕ} {m : ℕ}
    (hs : IsBatchSequence (proc i) B S) (hp : ∀ j, proc i j ≤ m) :
    IsBatchSequence (proc i) B (fun k => min (S k) (cap B m k)) := by
  intro j k hj
  have hd : batchLength (proc i) B (B j) ≤ m := batchLength_le fun a _ => hp a
  have hr : rank B (B j) + 1 + 1 ≤ rank B (B k) + 1 := by have := rank_lt B hj; omega
  refine le_min ((Nat.add_le_add_right (min_le_left _ _) _).trans (hs j k hj)) ?_
  calc
    _ ≤ cap B m (B j) + m := Nat.add_le_add (min_le_right _ _) hd
    _ ≤ cap B m (B k) := by
      unfold cap
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ hr

private def scheduledRow (i : Instance) (B : Job i → ℕ) (S : ℕ → ℕ) (j : Job i) : Row :=
  (S (B j), completion (proc i) B S j,
    if dueDate i j < completion (proc i) B S j then weight i j else 0)

private theorem valid_complete {i : Instance} {B : Job i → ℕ} {S : ℕ → ℕ}
    (hw : WellFormed i) (hs : IsBatchSequence (proc i) B S) (hr : ∀ j, release i j ≤ S (B j))
    (hk : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) B S j),
      weight i j ≤ i.2) : Valid i (List.ofFn (scheduledRow i B S)) := by
  have hpos (j : Job i) : 0 < proc i j := hw _ (List.get_mem _ _)
  have hstrict (j k : Job i) (h : B j < B k) : S (B j) < S (B k) := by
    have hseq := hs j k h
    have hlen := proc_le_batchLength (proc i) B j
    have hpositive := hpos j
    omega
  refine ⟨pairedFits.mpr ?_, ?_, ?_⟩
  · intro j
    refine ⟨hpos j, hr j, Nat.add_le_add_left (proc_le_batchLength (proc i) B j) _, ?_⟩
    change completion (proc i) B S j ≤ dueDate i j ∨ weight i j ≤ _
    by_cases h : dueDate i j < completion (proc i) B S j
    · exact Or.inr (by simp [scheduledRow, h])
    · exact Or.inl (Nat.le_of_not_gt h)
  · intro r hj q hk'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hj
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hk'
    constructor
    · intro he
      change S (B j) = S (B k) at he
      have hb : B j = B k := by
        rcases lt_trichotomy (B j) (B k) with h | h | h
        · exact (ne_of_lt (hstrict j k h) he).elim
        · exact h
        · exact (ne_of_gt (hstrict k j h) he).elim
      simp [scheduledRow, completion, hb]
    · intro he
      change S (B j) < S (B k) at he
      have hb : B j < B k := by
        rcases lt_trichotomy (B j) (B k) with h | h | h
        · exact h
        · simp [h] at he
        · exact (not_lt_of_ge (hstrict k j h).le he).elim
      exact hs j k hb
  · simpa [List.map_ofFn, List.sum_ofFn, scheduledRow, Finset.sum_filter] using hk

private theorem short_certificate {i : Instance}
    (h : WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i) :
    ∃ rs : Certificate, Valid i rs ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 5) := by
  obtain ⟨hw, B, S, hs, hr, hk⟩ := h
  let m := (bitEncode i).length
  let M := 2 ^ m
  let T := fun k => min (S k) (cap B M k)
  have hn : i.1.length < m := by
    have := PolyRaw.length_le_encode_list i.1
    unfold m
    rw [PolyRaw.length_encode_prod]
    omega
  have sizes (j : Job i) : (proc i j).size ≤ m ∧ (release i j).size ≤ m ∧
      (weight i j).size ≤ m := by
    have hj : (bitEncode (i.1.get j)).length ≤ m :=
      (PolyRaw.length_encode_mem_le (List.get_mem _ _)).trans (PolyRaw.length_encode_fst_le i)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hj
    unfold proc release weight
    omega
  have hp (j : Job i) : proc i j < M := Nat.size_le.mp (sizes j).1
  have hb (j : Job i) : batchLength (proc i) B (B j) < M := by
    have hm : 0 < M := by unfold M; positivity
    unfold batchLength
    exact (Finset.sup_lt_iff hm).mpr fun k _ => hp k
  have hr' (j : Job i) : release i j ≤ T (B j) := by
    have hrel : release i j < M := Nat.size_le.mp (sizes j).2.1
    refine le_min (hr j) (hrel.le.trans ?_)
    unfold cap
    simpa using Nat.mul_le_mul_right M (Nat.succ_le_succ (Nat.zero_le (rank B (B j))))
  have hK' : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) B T j),
      weight i j ≤ i.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by simp)) hk
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (Nat.add_le_add_right (min_le_left _ _) _)
  refine ⟨List.ofFn (scheduledRow i B T),
    valid_complete hw (capped_sequence hs fun j => (hp j).le) hr' hK', ?_⟩
  have hsize (j : Job i) : (completion (proc i) B T j).size ≤ 2 * m := by
    have hrank : rank B (B j) ≤ i.1.length := by
      unfold rank
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Job i)))
        (p := fun a => B a < B j)
    have hc : completion (proc i) B T j < (rank B (B j) + 1) * M + M := by
      exact Nat.add_lt_add_of_le_of_lt (min_le_right _ _) (hb j)
    apply Nat.size_le.mpr
    calc
      _ < (rank B (B j) + 1 + 1) * M := by rwa [Nat.add_one_mul]
      _ ≤ M * M := Nat.mul_le_mul_right _ (by
        have hm : m < 2 ^ m := Nat.lt_two_pow_self
        change rank B (B j) + 1 + 1 ≤ 2 ^ m
        omega)
      _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]
  -- Each row built from T uses at most 4m + 1 bits per delimited time and m for the allowance.
  refine (PolyRaw.length_encode_list_le _ (9 * m + 2) ?_).trans ?_
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hc := hsize j
    have ht : (T (B j)).size ≤ 2 * m := (Nat.size_le_size (Nat.le_add_right _ _)).trans hc
    have hw' := (sizes j).2.2
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, scheduledRow]
    split
    · omega
    · rw [Nat.size_zero]
      omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn.le (by omega)

end Helpers

open MetaMathlibExt.BitstringEncoding in
/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES
(`1|p-batch;r_i|Σw_iU_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unboundedParallelBatchingReleaseWeightedLateJobs_mem_NP :
    unboundedParallelBatchingReleaseWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hcRow := polyCanonical_prod hc (polyCanonical_prod hc hc)
  have hdRow := polyDecodable_prod hd (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hcRow)) hc)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hdRow)) hd)
    (polyCanonical_list hcRow) (polyDecodable_list hdRow) ?_ polyCheck
    (fun _ _ hv => valid_sound (check_spec.mp hv))
    (Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;>
      simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, hx]
  · intro i hi
    obtain ⟨rs, hv, hlen⟩ := short_certificate hi
    exact ⟨rs, check_spec.mpr hv, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs
