/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP

A certificate gives each task a row (start, finish, tardiness, running total of the tardiness,
position). The verifier checks the decoded rows against the tasks, compares consecutive rows
and checks every pair for conflicts. `mem_NP_of_polyRaw` handles the bitstring encodings.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Input := TotalTardinessWithReleaseTimesInstance

/-- Start time, finish time, tardiness, running total of the tardiness, and position. -/
private abbrev Row := ℕ × ℕ × (ℕ × ℕ × ℕ)

private def pad : Row := (0, 0, 0, 0, 0)

/-- The checks of a certificate row `r` against a task `(l, r₀, d)` of length `l`, release time
`r₀` and deadline `d`, and against the bound `k`: the row's tardiness is the excess of its finish
over `d` (zero when the task is on time), its finish is its start plus `l`, it starts no earlier
than `r₀`, its running total is at most `k`, and `l` and `d` are positive. -/
private def fits (k : ℕ) (task : ℕ × ℕ × ℕ) (r : Row) : Bool :=
  (decide (task.2.2 < r.2.1) && decide (r.2.2.1 + task.2.2 = r.2.1) ||
      !decide (task.2.2 < r.2.1) && decide (r.2.2.1 = 0)) &&
    decide (r.1 + task.1 = r.2.1) && !decide (r.1 < task.2.1) && !decide (k < r.2.2.2.1) &&
    decide (0 < task.1) && decide (0 < task.2.2)

/-- Two rows have the same position or occupy disjoint intervals. -/
private def compatible (a b : Row) : Bool :=
  decide (a.2.2.2.2 = b.2.2.2.2) || !decide (b.1 < a.2.1) || !decide (a.1 < b.2.1)

-- After the checks of `fits`, only the trailing pad has finish time zero.
private def follows (a b : Row) : Bool :=
  decide (b.2.1 = 0) || (decide (a.2.2.2.1 + b.2.2.1 = b.2.2.2.1) && decide (a.2.2.2.2 < b.2.2.2.2))

/-- One row per task, each passing `fits`. -/
private def rowsFit (i : Input) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && (i.1.zip rs).all fun p => fits i.2 p.1 p.2

/-- Each row follows the row before it, the first row follows the pad, and the list closes with
the pad. -/
private def rowsChain (rs : List Row) : Bool :=
  ((rs ++ [pad]).zip (pad :: rs)).all fun p => follows p.2 p.1

/-- Every two rows pass `compatible`. -/
private def rowsDisjoint (rs : List Row) : Bool :=
  rs.all fun a => rs.all (compatible a)

private def check (i : Input) (rs : List Row) : Bool :=
  decide (0 < i.2) && rowsFit i rs && rowsChain rs && rowsDisjoint rs

/-! ### The checks on the rows of a schedule -/

private theorem all_zip_ofFn {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β)
    (p : α × β → Bool) :
    ((List.ofFn a).zip (List.ofFn b)).all p = true ↔ ∀ t, p (a t, b t) = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih (fun t => a t.succ) (fun t => b t.succ), Fin.forall_fin_succ]

/-- The rows preceded by the pad. -/
private def padded {n : ℕ} (r : Fin n → Row) : Fin (n + 1) → Row := Fin.cases pad r

private theorem rowsFit_ofFn (i : Input) (r : Task i → Row) :
    rowsFit i (List.ofFn r) = true ↔ ∀ t, fits i.2 (i.1.get t) (r t) = true := by
  have h := all_zip_ofFn i.1.get r fun q => fits i.2 q.1 q.2
  rw [List.ofFn_get] at h
  simp [rowsFit, h]

private theorem rowsChain_ofFn {n : ℕ} (r : Fin n → Row) :
    rowsChain (List.ofFn r) = true ↔ ∀ t, follows (padded r t.castSucc) (r t) = true := by
  have hl : List.ofFn r ++ [pad] = List.ofFn (Fin.snoc r pad) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr : pad :: List.ofFn r = List.ofFn (padded r) := (List.ofFn_cons pad r).symm
  unfold rowsChain
  rw [hl, hr, all_zip_ofFn, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

private theorem rowsDisjoint_ofFn {n : ℕ} (r : Fin n → Row) :
    rowsDisjoint (List.ofFn r) = true ↔ ∀ t u, compatible (r t) (r u) = true := by
  simp [rowsDisjoint, List.all_eq_true, List.mem_ofFn]

private theorem check_iff (i : Input) (r : Task i → Row) :
    check i (List.ofFn r) = true ↔
      0 < i.2 ∧ (∀ t, fits i.2 (i.1.get t) (r t) = true) ∧
      (∀ t, follows (padded r t.castSucc) (r t) = true) ∧
      ∀ t u, compatible (r t) (r u) = true := by
  rw [← rowsFit_ofFn, ← rowsChain_ofFn, ← rowsDisjoint_ofFn]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem fits_iff (i : Input) (t : Task i) (a : Row) :
    fits i.2 (i.1.get t) a = true ↔
      0 < taskLength i t ∧ 0 < deadline i t ∧ releaseTime i t ≤ a.1 ∧
        a.1 + taskLength i t = a.2.1 ∧ a.2.2.1 = a.2.1 - deadline i t ∧ a.2.2.2.1 ≤ i.2 := by
  simp only [fits, taskLength, releaseTime, deadline, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨hτ, hc⟩, hrel⟩, hk⟩, hl⟩, hd⟩
    exact ⟨hl, hd, hrel, hc, by omega, hk⟩
  · rintro ⟨hl, hd, hrel, hc, hτ, hk⟩
    exact ⟨⟨⟨⟨⟨by omega, hc⟩, hrel⟩, hk⟩, hl⟩, hd⟩

private theorem sound (i : Input) (r : Task i → Row) (h : check i (List.ofFn r) = true) :
    WellFormed i ∧ TotalTardinessWithReleaseTimesFeasible i := by
  obtain ⟨hk, hf, hl, hp⟩ := (check_iff i r).mp h
  simp only [fits_iff] at hf
  let τ := fun t => (r t).2.2.1
  have step (t : Task i) : (padded r t.castSucc).2.2.2.1 + τ t = (r t).2.2.2.1 ∧
      (padded r t.castSucc).2.2.2.2 < (r t).2.2.2.2 := by
    have he := hl t
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.resolve_left (by have := hf t; omega)
  have hpos : StrictMono fun j => (padded r j).2.2.2.2 :=
    Fin.strictMono_iff_lt_succ.mpr fun t => by simpa [padded] using (step t).2
  have hsum (j : Fin (i.1.length + 1)) : (padded r j).2.2.2.1 = Fin.partialSum τ j := by
    induction j using Fin.induction with
    | zero => simp [padded, pad]
    | succ t ih =>
      rw [Fin.partialSum_succ, ← ih]
      simpa [padded] using (step t).1.symm
  have hne {t u : Task i} (htu : t ≠ u) : (r t).2.2.2.2 ≠ (r u).2.2.2.2 := by
    simpa [padded] using
      hpos.injective.ne (show t.succ ≠ u.succ from fun h => htu (Fin.succ_inj.mp h))
  have hdis {t u : Task i} (htu : t ≠ u) : (r t).2.1 ≤ (r u).1 ∨ (r u).2.1 ≤ (r t).1 := by
    have hc := hp t u
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, hne htu, false_or] at hc
    exact hc
  refine ⟨⟨fun x hx => ?_, hk⟩, fun t => (r t).1, ⟨fun t u htu => ?_, fun t u hlt => ?_⟩,
    fun t => (hf t).2.2.1, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hf t).1, (hf t).2.1⟩
  · dsimp only at htu
    by_contra hne'
    have := hdis hne'
    have := hf t
    have := hf u
    omega
  · dsimp only at hlt ⊢
    have htu : t ≠ u := by
      rintro rfl
      exact lt_irrefl _ hlt
    have := hdis htu
    have := hf t
    have := hf u
    omega
  · have bound (j : Fin (i.1.length + 1)) : (padded r j).2.2.2.1 ≤ i.2 := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ t => simpa [padded] using (hf t).2.2.2.2.2
    have hb := bound (Fin.last _)
    rw [hsum] at hb
    have htot : Fin.partialSum τ (Fin.last _) = ∑ t, τ t := by
      simp [Fin.partialSum, List.take_of_length_le, List.sum_ofFn]
    have hterm (t : Task i) : (r t).1 + taskLength i t - deadline i t = τ t := by
      change _ = (r t).2.2.1
      have := hf t
      omega
    calc ∑ t ∈ Finset.univ.filter (fun t => deadline i t < (r t).1 + taskLength i t),
          ((r t).1 + taskLength i t - deadline i t)
        = ∑ t, ((r t).1 + taskLength i t - deadline i t) :=
          Finset.sum_filter_of_ne fun t _ h => by omega
      _ = ∑ t, τ t := Finset.sum_congr rfl fun t _ => hterm t
      _ ≤ i.2 := htot ▸ hb

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : TotalTardinessWithReleaseTimesFeasible i) :
    ∃ r : Task i → Row, check i (List.ofFn r) = true ∧ ∀ t, (r t).2.2.2.2 ≤ i.1.length := by
  obtain ⟨σ, ⟨hinj, hord⟩, hrel, hb⟩ := hf
  let c := fun t => σ t + taskLength i t
  let τ := fun t => c t - deadline i t
  let r : Task i → Row := fun t => (σ t, c t, τ t, Fin.partialSum τ t.succ, t.val + 1)
  have hsum : ∑ t, τ t ≤ i.2 :=
    (Finset.sum_filter_of_ne fun t _ h => by simp only [τ, c] at h; omega).symm.trans_le hb
  have hprev (j : Fin (i.1.length + 1)) :
      (padded r j).2.2.2.1 = Fin.partialSum τ j ∧ (padded r j).2.2.2.2 = j.val := by
    cases j using Fin.cases with
    | zero => simp [padded, pad]
    | succ t => simp [padded, r]
  refine ⟨r, (check_iff i r).mpr ⟨hw.2, fun t => ?_, fun t => ?_, fun t u => ?_⟩,
    fun t => t.isLt⟩
  · obtain ⟨hl, hd⟩ := hw.1 _ (List.get_mem i.1 t)
    have hprefix : Fin.partialSum τ t.succ ≤ ∑ u, τ u := by
      rw [Fin.partialSum, ← List.sum_ofFn]
      exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
    exact (fits_iff i t _).mpr ⟨hl, hd, hrel t, rfl, rfl, hprefix.trans hsum⟩
  · obtain ⟨h₁, h₂⟩ := hprev t.castSucc
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨?_, ?_⟩
    · rw [h₁]
      exact (Fin.partialSum_succ τ t).symm
    · rw [h₂]
      simp [r]
  · by_cases htu : t = u
    · simp [compatible, htu]
    · have key : c t ≤ σ u ∨ c u ≤ σ t := by
        rcases Nat.lt_or_gt_of_ne fun h => htu (hinj h) with h | h
        · exact Or.inl (hord u t h)
        · exact Or.inr (hord t u h)
      simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      rcases key with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-! ### Verification on decoded schedules -/

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck : PolyRaw (fun p : Input × List Row => check p.1 p.2) := by
  unfold check rowsFit rowsChain rowsDisjoint fits follows compatible
  fun_prop

-- For the rows constructed by `complete`, the positions fit in the task count.
-- The other fields are at most the corresponding deadline plus the tardiness bound.
private theorem short {i : Input} (r : Task i → Row) (h : check i (List.ofFn r) = true)
    (hpos : ∀ t, (r t).2.2.2.2 ≤ i.1.length) :
    (bitEncode (List.ofFn r)).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  have hi := length_bitEncode_prod i
  rw [BinaryNatEncoding.length_bitEncode] at hi
  have hn : i.1.length ≤ (bitEncode i).length := by
    have := length_le_length_bitEncode i.1
    omega
  obtain ⟨_, hf, hl, _⟩ := (check_iff i r).mp h
  refine (length_bitEncode_list_le (m := 9 * (bitEncode i).length + 4) fun a ha => ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨_, _, _, hc, hτ, hb⟩ := (fits_iff i t _).mp (hf t)
  have he := hl t
  simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  have hτK : (r t).2.2.1 ≤ i.2 := by omega
  have hsum : (deadline i t + i.2).size ≤ (bitEncode i).length := by
    have hd := length_bitEncode_le_of_mem (List.get_mem i.1 t)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hd
    refine (size_add_le _ _).trans ?_
    unfold deadline
    omega
  have hfinish := (Nat.size_le_size (show (r t).2.1 ≤ deadline i t + i.2 by omega)).trans hsum
  have hstart := Nat.size_le_size (Nat.le.intro hc)
  have htard := Nat.size_le_size hτK
  have htotal := Nat.size_le_size hb
  have hindex := (size_le_self _).trans (hpos t)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem totalTardinessWithReleaseTimes_mem_NP :
    totalTardinessWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ct := polyCanonical_prod c (polyCanonical_prod c c)
  have dt := polyDecodable_prod d (polyDecodable_prod d d)
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TotalTardinessWithReleaseTimesFeasible i)
      (polyCanonical_prod (polyCanonical_list ct) c) (polyDecodable_prod (polyDecodable_list dt) d)
      (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c ct)))
      (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d dt)))
      (fun x => ?_) polyCheck (fun i rs hc => ?_) (X * (C 18 * X + C 9)) ?_
  · cases hx : bitDecode (α := Input) x <;> simp [totalTardinessWithReleaseTimesDec, hx]
  · have hn : i.1.length = rs.length := by
      simp only [check, rowsFit, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.2.1
    obtain ⟨r, rfl⟩ : ∃ r : Task i → Row, rs = List.ofFn r := by
      refine ⟨fun t => rs.get (Fin.cast hn t), ?_⟩
      exact List.ext_getElem (by simpa using hn.symm) (by intros; simp)
    exact sound i r hc
  · rintro i ⟨hw, hf⟩
    obtain ⟨r, hr, hpos⟩ := complete hw hf
    exact ⟨List.ofFn r, hr, by simpa using short r hr hpos⟩

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
