/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sequencing to minimize weighted tardiness belongs to NP

The verifier checks that all lengths, weights, deadlines and the budget are positive and
that the certificate gives one natural start time per job. It compares starts and finishes by
job index, so even identical jobs must run separately, and sums the weighted tardiness directly.

For such a well-formed instance, if the total weighted tardiness is within budget, each job
starts no later than its deadline plus the budget, since its weight is positive. Thus the list
of starts built from such a schedule has encoded length at most $n(2n+1)$ for a canonical
instance encoding of length $n$.

The polynomial-time many-one reduction
from SAT (`Cslib.CookLevin.satDec`), `satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness`,
is proved in `CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := SequencingToMinimizeWeightedTardinessInstance

private def check (i : Input) (starts : List ℕ) : Bool :=
  let indices := List.range i.1.length
  let job := fun j => i.1.getD j (0, 0, 0)
  let start := fun j => starts.getD j 0
  let finish := fun j => start j + (job j).1
  let charges := indices.map fun j => (finish j - (job j).2.2) * (job j).2.1
  decide (starts.length = i.1.length) &&
    i.1.all (fun x => decide (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2)) && decide (0 < i.2) &&
    (indices.all fun j => indices.all fun k =>
      decide (j = k) || decide (start k < start j) || decide (finish j ≤ start k)) &&
    decide (charges.sum ≤ i.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : Input × List ℕ => check z.1 z.2) := by
  simp only [check]
  fun_prop

private def cost (i : Input) (s : Task i → ℕ) (j : Task i) :=
  (s j + taskLength i j - deadline i j) * weight i j

private theorem check_iff (i : Input) (starts : List ℕ) :
    let s := fun j : Task i => starts.getD j.val 0
    check i starts = true ↔ starts.length = i.1.length ∧ WellFormed i ∧
      IsOneProcessorSchedule (taskLength i) s ∧ ∑ j, cost i s j ≤ i.2 := by
  intro s
  have loop (p : ℕ → Bool) :
      (List.range i.1.length).all p = true ↔ ∀ j : Task i, p j.val = true := by
    simp only [List.all_eq_true, List.mem_range, Fin.forall_iff]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, loop, List.all_eq_true,
    Bool.or_eq_true, Fin.val_inj, List.getD_eq_get, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range, WellFormed, and_assoc, or_assoc]
  refine and_congr_right fun _ => and_congr_right fun hw => and_congr_right fun _ =>
    and_congr_left fun _ => ?_
  change (∀ j k : Task i, j = k ∨ s k < s j ∨ s j + taskLength i j ≤ s k) ↔
    IsOneProcessorSchedule (taskLength i) s
  constructor
  · intro h
    constructor
    · intro j k heq
      have hpos : 0 < taskLength i j := (hw _ (List.get_mem _ j)).1
      rcases h j k with h | h | h
      · exact h
      · omega
      · omega
    · intro k j hlt
      rcases h j k with h | h | h
      · subst k; omega
      · omega
      · exact h
  · rintro ⟨hinj, hsep⟩ j k
    rcases lt_trichotomy (s k) (s j) with hlt | heq | hgt
    · exact .inr (.inl hlt)
    · exact .inl (hinj heq.symm)
    · exact .inr (.inr (hsep k j hgt))

private theorem witness_bound {i : Input} {s : Task i → ℕ} (hw : WellFormed i)
    (ht : ∑ j, cost i s j ≤ i.2) :
    (bitEncode (List.ofFn s)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans ?_
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have paid : cost i s j ≤ i.2 :=
      (Finset.single_le_sum (f := cost i s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht
    have hpos : 0 < weight i j := (hw.1 _ (List.get_mem _ j)).2.1
    have late := (Nat.le_mul_of_pos_right _ hpos).trans paid
    have due : (bitEncode (deadline i j)).length ≤ (bitEncode i.1).length :=
      (PolyRaw.length_encode_snd_le (i.1.get j).2).trans
        ((PolyRaw.length_encode_snd_le (i.1.get j)).trans
          (PolyRaw.length_encode_mem_le (List.get_mem _ j)))
    refine (PolyRaw.length_encode_nat_mono (show s j ≤ deadline i j + i.2 by omega)).trans
      ((PolyRaw.length_encode_add_le _ _).trans ?_)
    rw [PolyRaw.length_encode_prod i]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.1).trans
      (PolyRaw.length_encode_fst_le i))

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeWeightedTardiness_mem_NP :
    sequencingToMinimizeWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ SequencingToMinimizeWeightedTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))) hc)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
    (polyCanonical_list hc) (polyDecodable_list hd) ?_ polyCheck ?_
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [sequencingToMinimizeWeightedTardinessDec, hx]
  · intro i starts h
    obtain ⟨-, hw, hs, ht⟩ := (check_iff i starts).mp h
    exact ⟨hw, _, hs, (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ht⟩
  · rintro i ⟨hw, s, hs, ht⟩
    rw [Finset.sum_filter_of_ne (by
      intro j _ hne
      exact lt_of_not_ge fun hle => hne (by rw [Nat.sub_eq_zero_of_le hle, zero_mul]))] at ht
    refine ⟨List.ofFn s, (check_iff i _).mpr ?_, by simpa using witness_bound (s := s) hw ht⟩
    have get : (fun j : Task i => (List.ofFn s).getD j.val 0) = s := by
      funext j
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [get]
    exact ⟨List.length_ofFn, hw, hs, ht⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
