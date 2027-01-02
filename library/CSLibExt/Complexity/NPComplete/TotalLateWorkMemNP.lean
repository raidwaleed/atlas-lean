/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalLateWorkDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Single-machine total late work belongs to NP

A row for each job gives its start and finish, an allowance `v` for its late work and
`d + v`, and the number and total allowance of jobs from this row onwards. Consecutive
rows certify the suffix sums by addition. The suffix counts distinguish even identical
jobs in the pairwise non-overlap check. The allowance suffices exactly when it covers the
whole processing time or the job finishes by `d + v`, so the verifier needs no subtraction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open MetaMathlibExt BitstringEncoding
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Removing idle time, reserving one tick even for a zero-length job -/

private theorem compact {n : ℕ} {p σ : Fin n → ℕ} (h : IsOneProcessorSchedule p σ) :
    ∃ τ, IsOneProcessorSchedule p τ ∧ (∀ j, τ j ≤ σ j) ∧
      ∀ j, τ j ≤ ∑ k, max 1 (p k) := by
  let f (k : Fin n) := max 1 (p k)
  let before (j : Fin n) := Finset.univ.filter fun k => σ k < σ j
  let τ (j : Fin n) := (before j).sum f
  have step {a b : Fin n} (hab : σ a < σ b) : τ a + f a ≤ τ b := by
    have ha : a ∉ before a := by simp [before]
    rw [show τ a + f a = (insert a (before a)).sum f by
      rw [Finset.sum_insert ha, add_comm]]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [before, hab]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hk).2 hab⟩
  have strict {a b : Fin n} (hab : σ a < σ b) : τ a < τ b := by
    have := step hab
    unfold f at this
    omega
  refine ⟨τ, ⟨?_, ?_⟩, ?_, fun j => Finset.sum_le_sum_of_subset (Finset.subset_univ _)⟩
  · intro a b he
    exact h.1 (le_antisymm (le_of_not_gt fun hl => (strict hl).ne he.symm)
      (le_of_not_gt fun hl => (strict hl).ne he))
  · intro b a hab
    have hl : σ a < σ b := lt_of_not_ge fun hba => by
      rcases hba.eq_or_lt with he | hl
      · exact hab.ne (congrArg τ (h.1 he.symm))
      · exact (strict hl).not_ge hab.le
    exact (Nat.add_le_add_left (le_max_right 1 (p a)) _).trans (step hl)
  · suffices ∀ s : Finset (Fin n), ∀ j, (∀ k ∈ s, σ k < σ j) → s.sum f ≤ σ j from
      fun j => this (before j) j fun _ hk => (Finset.mem_filter.mp hk).2
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro j hj
      by_cases hs : s.Nonempty
      · obtain ⟨a, ha, hm⟩ := s.exists_max_image σ hs
        have he := ih (s.erase a) (Finset.erase_ssubset ha) a fun k hk =>
          (hm k (Finset.mem_erase.mp hk).2).lt_of_ne (fun eq => (Finset.mem_erase.mp hk).1 (h.1 eq))
        rw [← Finset.sum_erase_add s f ha]
        have := h.2 j a (hj a ha)
        have := hj a ha
        unfold f at *
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-! ### The decoded verifier -/

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def stop : Row := ((0, 0), (0, 0), (0, 0))

private def fits (K : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (r.1.1 + job.1 = r.1.2) && decide (job.2 + r.2.1.1 = r.2.1.2) &&
    (!decide (r.2.1.1 < job.1) || !decide (r.2.1.2 < r.1.2)) && !decide (K < r.2.2.2)

private def link (r t : Row) : Bool :=
  decide (t.2.2.1 + 1 = r.2.2.1) && decide (r.2.1.1 + t.2.2.2 = r.2.2.2)

private def apart (r t : Row) : Bool :=
  decide (r.2.2.1 = t.2.2.1) ||
    (decide (r.1.1 < t.1.1) && !decide (t.1.1 < r.1.2)) ||
    (decide (t.1.1 < r.1.1) && !decide (r.1.1 < t.1.2))

private def chain (rs : List Row) : Bool :=
  (rs.zip (rs ++ [stop]).tail).all fun q => link q.1 q.2

private def check (i : TotalLateWorkInstance) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && (i.1.zip rs).all (fun q => fits i.2 q.1 q.2) &&
    chain rs && rs.all fun r => rs.all (apart r)

private def stamp {n : ℕ} (v : Fin n → ℕ) (j : Fin n) : ℕ × ℕ :=
  (n - j.val, ∑ k, if j ≤ k then v k else 0)

private theorem head_stamp {n : ℕ} (r : Fin n → Row)
    (h : ∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j) :
    ((List.ofFn r).headD stop).2.2 = (n, ∑ k, (r k).2.1.1) := by
  cases n with
  | zero => simp [stop]
  | succ n => simp [List.ofFn_succ, h, stamp]

private theorem chain_iff {n : ℕ} (r : Fin n → Row) :
    chain (List.ofFn r) = true ↔ ∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j := by
  have cons (a : Row) (l : List Row) :
      chain (a :: l) = (link a (l.headD stop) && chain l) := by
    cases l <;> rfl
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    let t (j : Fin n) := r j.succ
    have tail (j : Fin n) : stamp (fun k => (r k).2.1.1) j.succ =
        stamp (fun k => (t k).2.1.1) j := by
      simp [stamp, Fin.sum_univ_succ, t]
    rw [List.ofFn_succ, cons, Bool.and_eq_true_iff, Fin.forall_fin_succ]
    simp only [tail]
    refine (and_congr_right fun _ => ih t).trans (and_congr_left fun ht => ?_)
    change link (r 0) ((List.ofFn t).headD stop) = true ↔ _
    simp only [link, Bool.and_eq_true, decide_eq_true_eq]
    rw [head_stamp t ht]
    simp [stamp, Fin.sum_univ_succ, t, Prod.ext_iff, eq_comm]

private theorem check_iff (i : TotalLateWorkInstance) (r : Job i → Row) :
    check i (List.ofFn r) = true ↔
      (∀ j, fits i.2 (i.1.get j) (r j) = true) ∧
      (∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j) ∧
      ∀ j k, apart (r j) (r k) = true := by
  have zip {n : ℕ} (a : Fin n → ℕ × ℕ) (b : Fin n → Row) :
      ((List.ofFn a).zip (List.ofFn b)).all (fun q => fits i.2 q.1 q.2) = true ↔
        ∀ j, fits i.2 (a j) (b j) = true := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.ofFn_succ, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, ih, Fin.forall_fin_succ]
  have hz := zip i.1.get r
  rw [List.ofFn_get] at hz
  simp only [check, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true, hz,
    chain_iff, List.all_eq_true, List.mem_ofFn, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h j k => h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  · rintro h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact h j k

private theorem sound {i : TotalLateWorkInstance} {rs : List Row} (h : check i rs = true) :
    TotalLateWorkFeasible i := by
  have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  let r (j : Job i) := rs.get (Fin.cast hl j)
  have hr : List.ofFn r = rs := (List.ofFn_congr hl.symm rs.get).symm.trans (List.ofFn_get _)
  rw [← hr, check_iff] at h
  obtain ⟨hf, hs, ha⟩ := h
  let v (j : Job i) := (r j).2.1.1
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hf
  simp only [apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, hs, stamp] at ha
  refine ⟨fun j => (r j).1.1, ⟨?_, ?_⟩, ?_⟩
  · intro j k he
    change (r j).1.1 = (r k).1.1 at he
    have := ha j k
    omega
  · intro j k hk
    change (r k).1.1 < (r j).1.1 at hk
    change (r k).1.1 + processingTime i k ≤ (r j).1.1
    have := ha j k
    have := hf k
    have hne : j ≠ k := by rintro rfl; omega
    unfold processingTime
    omega
  · refine (Finset.sum_le_sum (g := v) ?_).trans ?_
    · intro j _
      have := hf j
      change lateWork i j ((r j).1.1 + processingTime i j) ≤ v j
      unfold v lateWork processingTime dueDate
      omega
    · by_cases hn : 0 < i.1.length
      · let j : Job i := ⟨0, hn⟩
        have hb := (hf j).2
        have hj (k : Job i) : j ≤ k := Nat.zero_le _
        rw [hs] at hb
        simpa only [stamp, hj, ite_true] using hb
      · have : IsEmpty (Job i) := ⟨fun j => hn (Nat.zero_lt_of_lt j.isLt)⟩
        simp

private def cost (i : TotalLateWorkInstance) (σ : Job i → ℕ) (j : Job i) : ℕ :=
  lateWork i j (σ j + processingTime i j)

private def row (i : TotalLateWorkInstance) (σ : Job i → ℕ) (j : Job i) : Row :=
  ((σ j, σ j + processingTime i j), (cost i σ j, dueDate i j + cost i σ j), stamp (cost i σ) j)

private theorem suffix_le {n : ℕ} (v : Fin n → ℕ) (j : Fin n) :
    (stamp v j).2 ≤ ∑ k, v k := by
  simp only [stamp]
  apply Finset.sum_le_sum
  intro k _
  split <;> omega

private theorem complete {i : TotalLateWorkInstance} (h : TotalLateWorkFeasible i) :
    ∃ τ : Job i → ℕ, (∀ j, τ j ≤ ∑ k, max 1 (processingTime i k)) ∧
      check i (List.ofFn (row i τ)) = true := by
  obtain ⟨σ, hσ, hK⟩ := h
  obtain ⟨τ, hτ, he, hb⟩ := compact hσ
  have hsum : ∑ j, cost i τ j ≤ i.2 := by
    refine le_trans (Finset.sum_le_sum ?_) hK
    intro j _
    have := he j
    unfold cost lateWork
    omega
  refine ⟨τ, hb, (check_iff _ _).2 ⟨?_, fun j => rfl, ?_⟩⟩
  · intro j
    have := (suffix_le (cost i τ) j).trans hsum
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    simp only [row]
    refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, this⟩
    unfold cost lateWork processingTime dueDate
    omega
  · intro j k
    simp only [apart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    simp only [row]
    rcases lt_trichotomy (τ j) (τ k) with h | h | h
    · exact Or.inl (Or.inr ⟨h, hτ.2 k j h⟩)
    · rw [hτ.1 h]; exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨h, hτ.2 j k h⟩

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail in
private theorem polyCheck :
    PolyRaw (fun z : TotalLateWorkInstance × List Row => check z.1 z.2) := by
  unfold check fits chain link apart
  fun_prop

/-! ### A quadratic length bound for the constructed witness -/

private theorem row_bound {i : TotalLateWorkInstance}
    {τ : Job i → ℕ} (hb : ∀ j, τ j ≤ ∑ k, max 1 (processingTime i k)) (j : Job i) :
    (bitEncode (row i τ j)).length ≤ 30 * ((bitEncode i).length + 2) + 7 := by
  let B := 2 ^ ((bitEncode i).length + 2)
  have hl := PolyRaw.length_encode_fst_le i
  have hn := (PolyRaw.length_le_encode_list i.1).trans hl
  have hB : (bitEncode i).length + 2 < B := Nat.lt_two_pow_self
  have hp (k : Job i) : max (processingTime i k) (dueDate i k) < B := by
    have hk := (PolyRaw.length_encode_mem_le (i.1.get_mem k)).trans hl
    rw [BinaryNatEncoding.bitEncode_pair_nat_length] at hk
    unfold processingTime dueDate
    exact max_lt (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))
  have hm : (∑ k, max 1 (processingTime i k)) ≤ i.1.length * B := by
    simpa [Job] using Finset.sum_le_card_nsmul Finset.univ
      (fun k => max 1 (processingTime i k)) B (fun k _ => by have := hp k; omega)
  have hc (k : Job i) : cost i τ k ≤ processingTime i k := min_le_left _ _
  have hs : (stamp (cost i τ) j).2 ≤ i.1.length * B := by
    refine (suffix_le _ _).trans ((Finset.sum_le_sum ?_).trans hm)
    exact fun k _ => (hc k).trans (le_max_right _ _)
  have size (a : ℕ) (h : a ≤ i.1.length * B + 2 * B) :
      a.size ≤ 2 * ((bitEncode i).length + 2) := by
    apply Nat.size_le.mpr
    rw [two_mul, pow_add]
    apply h.trans_lt
    rw [← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right (show i.1.length + 2 < B by omega) (by omega : 0 < B)
  have ht := (hb j).trans hm
  have := hp j
  have := hc j
  have h₁ := size (τ j) (by omega)
  have h₂ := size (τ j + processingTime i j) (by omega)
  have h₃ := size (cost i τ j) (by omega)
  have h₄ := size (dueDate i j + cost i τ j) (by omega)
  have h₅ := size (stamp (cost i τ) j).1 (by simp only [stamp]; omega)
  have h₆ := size (stamp (cost i τ) j).2 (by omega)
  conv_lhs => simp only [row, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **SINGLE-MACHINE TOTAL LATE WORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem totalLateWork_mem_NP :
    totalLateWorkDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := TotalLateWorkFeasible)
    (polyCanonical_prod (polyCanonical_list cp) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list dp) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cp cp)))
    (polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dp dp)))
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X * (Polynomial.C 60 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 15)) ?_
  · cases hx : bitDecode (α := TotalLateWorkInstance) x <;> simp [totalLateWorkDec, hx]
  · intro i hi
    obtain ⟨τ, hb, hc⟩ := complete hi
    refine ⟨List.ofFn (row i τ), hc, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    refine (PolyRaw.length_encode_list_le _ (30 * ((bitEncode i).length + 2) + 7) ?_).trans
      (Nat.mul_le_mul ?_ (by omega))
    · intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact row_bound hb j
    · rw [List.length_ofFn]
      exact (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
