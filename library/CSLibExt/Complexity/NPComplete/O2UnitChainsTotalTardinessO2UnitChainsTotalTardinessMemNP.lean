/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# OPEN SHOP `O2|p_ij=1;chains|ΣT_i` belongs to NP

This module proves `o2UnitChainsTotalTardiness_mem_NP`.

A certificate is a list of rows `(σ 0 j, σ 1 j)` of start times, read as `(0, 0)` where a row is
missing. The verifier checks that the arcs are distinct, name jobs and have pairwise different
tails and pairwise different heads, that the rows of the jobs form a two-machine open-shop schedule
obeying the arcs, and that its total tardiness is at most `K`. The start times increase along the
arcs, so the arcs then have no cycle and form chains.

In a schedule of total tardiness at most `K`, every job `j` is completed by time `d_j + K`. So the
list with exactly one row per job of such a schedule has an encoding of length at most quadratic in
that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := F3UnitChainsLateJobsInstance

/-! ### The check on decoded instances -/

/-- Row `j` of the list `z`: the start times `(σ 0 j, σ 1 j)` of job `j`. It is `(0, 0)` when `z`
has at most `j` rows. -/
private def row (z : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := z.getD j (0, 0)

/-- The arcs `A` are distinct, name jobs below the length of `d`, and no two different arcs share
a tail or a head. -/
private def arcsOk (d : List ℕ) (A : List (ℕ × ℕ)) : Bool :=
  decide (A.dedup = A) && A.all (fun a => decide (a.1 < d.length ∧ a.2 < d.length)) &&
    A.all fun a => A.all fun b => !(decide (a.1 = b.1) || decide (a.2 = b.2)) || decide (a = b)

/-- The rows of the jobs form a schedule: the two operations of a job start at different times, no
two jobs start at the same time on a machine, and both operations of `a.2` start after both
operations of `a.1` for every arc `a` in `A`. -/
private def rowsOk (d : List ℕ) (A z : List (ℕ × ℕ)) : Bool :=
  (List.range d.length).all (fun i => !decide ((row z i).1 = (row z i).2) &&
    (List.range d.length).all fun j => decide (i = j) ||
      !(decide ((row z i).1 = (row z j).1) || decide ((row z i).2 = (row z j).2))) &&
    A.all fun a => decide (((row z a.1).1 < (row z a.2).1 ∧ (row z a.1).1 < (row z a.2).2) ∧
      (row z a.1).2 < (row z a.2).1 ∧ (row z a.1).2 < (row z a.2).2)

/-- The tardiness of job `j`, with the start times in row `j` of `z` and due date `d_j`. -/
private def tardy (d : List ℕ) (z : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (if (row z j).1 < (row z j).2 then (row z j).2 else (row z j).1) + 1 - d.getD j 0

/-- The check of the rows `q.2` against the instance `q.1 = (d, A, K)`. -/
private def check (q : Input × List (ℕ × ℕ)) : Bool :=
  arcsOk q.1.1 q.1.2.1 && rowsOk q.1.1 q.1.2.1 q.2 &&
    decide (((List.range q.1.1.length).map (tardy q.1.1 q.2)).sum ≤ q.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check arcsOk rowsOk tardy row
  fun_prop

/-- The sum in `check` is the total tardiness of the schedule with the rows `z`. -/
private theorem sum_tardy (d : List ℕ) (z : List (ℕ × ℕ)) :
    ((List.range d.length).map (tardy d z)).sum =
      ∑ j : Fin d.length, (max (row z j).1 (row z j).2 + 1 - d.get j) := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tardy, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]
  split_ifs <;> omega

private theorem sound {x : Input} {z : List (ℕ × ℕ)} (h : check (x, z) = true) :
    WellFormed x ∧ O2UnitChainsTotalTardinessFeasible x := by
  obtain ⟨d, A, K⟩ := x
  simp only [check, arcsOk, rowsOk, sum_tardy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.dedup_eq_self] at h
  obtain ⟨⟨⟨⟨hnd, hrange⟩, hinj⟩, hjob, harc⟩, hK⟩ := h
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ A) a b → (row z a).1 < (row z b).1 := by
    intro a b hab
    induction hab with
    | single e => exact (harc _ e).1.1
    | tail _ e ih => exact ih.trans (harc _ e).1.1
  refine ⟨⟨hnd, hrange, fun a ha b hb e => (hinj a ha b hb).resolve_left fun h => h.1 e,
    fun a ha b hb e => (hinj a ha b hb).resolve_left fun h => h.2 e,
    fun i hi => lt_irrefl _ (key i i hi)⟩,
    fun k j => ![(row z j).1, (row z j).2] k, ⟨fun k i j he => ?_, fun j k k' he => ?_,
      fun i j hij k k' => ?_⟩, hK⟩
  · have := (hjob i i.isLt).2 j j.isLt
    refine Fin.ext (this.resolve_right fun h => ?_)
    fin_cases k
    exacts [h.1 he, h.2 he]
  · have := (hjob j j.isLt).1
    fin_cases k <;> fin_cases k' <;> simp at he ⊢ <;> omega
  · have := harc ((i : ℕ), (j : ℕ)) hij
    fin_cases k <;> fin_cases k'
    exacts [this.1.1, this.1.2, this.2.1, this.2.2]

/-- A well-formed instance with a feasible schedule has rows that pass `check` and whose encoding
has length at most quadratic in that of the instance. -/
private theorem complete {x : Input} (hw : WellFormed x)
    (hf : O2UnitChainsTotalTardinessFeasible x) : ∃ z, check (x, z) = true ∧
      (bitEncode z).length ≤ (bitEncode x).length * (6 * (bitEncode x).length + 3) := by
  obtain ⟨d, A, K⟩ := x
  obtain ⟨hnd, hrange, hsucc, hpred, -⟩ := hw
  obtain ⟨σ, ⟨hmach, hjob, hprec⟩, hK⟩ := hf
  dsimp only at σ hrange hmach hjob hprec hK
  have hrow (j : Fin d.length) : row (List.ofFn fun j => (σ 0 j, σ 1 j)) j = (σ 0 j, σ 1 j) := by
    simp [row]
  refine ⟨List.ofFn fun j => (σ 0 j, σ 1 j), ?_, ?_⟩
  · simp only [check, arcsOk, rowsOk, sum_tardy, hrow, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not, List.dedup_eq_self]
    refine ⟨⟨⟨⟨hnd, hrange⟩, fun a ha b hb => ?_⟩, fun i hi => ⟨fun e => ?_, fun j hj => ?_⟩,
      fun a ha => ?_⟩, hK⟩
    · by_cases hab : a = b
      · exact .inr hab
      · exact .inl ⟨fun e => hab (hsucc a ha b hb e), fun e => hab (hpred a ha b hb e)⟩
    · rw [hrow ⟨i, hi⟩] at e
      exact absurd (hjob _ e) (by decide)
    · rw [hrow ⟨i, hi⟩, hrow ⟨j, hj⟩]
      by_cases hij : i = j
      · exact .inl hij
      · exact .inr ⟨fun e => hij (congrArg Fin.val (hmach 0 e)),
          fun e => hij (congrArg Fin.val (hmach 1 e))⟩
    · obtain ⟨h1, h2⟩ := hrange a ha
      have hp := hprec ⟨a.1, h1⟩ ⟨a.2, h2⟩ ha
      rw [hrow ⟨a.1, h1⟩, hrow ⟨a.2, h2⟩]
      exact ⟨⟨hp 0 0, hp 0 1⟩, hp 1 0, hp 1 1⟩
  · -- Job `j` is completed by time `d_j + K`.
    have hd := PolyRaw.length_le_encode_list d
    have hx := PolyRaw.length_encode_prod (d, A, K)
    have hx' := PolyRaw.length_encode_prod (A, K)
    dsimp only at hx hx'
    refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode (d, A, K)).length + 1)
      fun p hp => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      have hj := (Finset.single_le_sum (fun j _ => Nat.zero_le (max (σ 0 j) (σ 1 j) + 1 - d.get j))
        (Finset.mem_univ j)).trans hK
      have h₀ := PolyRaw.length_encode_nat_mono (show σ 0 j ≤ d.get j + K by omega)
      have h₁ := PolyRaw.length_encode_nat_mono (show σ 1 j ≤ d.get j + K by omega)
      have h₂ := PolyRaw.length_encode_add_le (d.get j) K
      have h₃ := PolyRaw.length_encode_mem_le (d.get_mem j)
      rw [PolyRaw.length_encode_prod]
      dsimp only
      omega
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **OPEN SHOP `O2|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o2UnitChainsTotalTardiness_mem_NP :
    o2UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  have hC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun x => WellFormed x ∧ O2UnitChainsTotalTardinessFeasible x)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list hC) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hD) polyDecodable_nat))
    (polyCanonical_list hC) (polyDecodable_list hD) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (.X * (.C 6 * .X + .C 3)) fun a h => ?_
  · cases hx : bitDecode (α := Input) x <;> simp [o2UnitChainsTotalTardinessDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness
