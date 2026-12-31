/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Indexes

/-!
# Two-processor weighted completion time belongs to NP

`twoProcessorTaskSizeWeightedCompletion_mem_NP` checks the load at each listed start.
Zero-weight tasks can wait until all positive-weight tasks have finished.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Input := TwoProcessorTaskSizeWeightedCompletionInstance
private abbrev Job (i : Input) := Fin i.1.1.length

private def cost (i : Input) (s : Job i → ℕ) :=
  ∑ j, weight i j * (s j + (i.1.1.get j).1)

private def active (i : Input) (s : Job i → ℕ) (t : ℕ) :=
  Finset.univ.filter fun j => 0 < weight i j ∧ s j ≤ t ∧ t < s j + (i.1.1.get j).1

private def load (i : Input) (s : Job i → ℕ) (t : ℕ) :=
  ∑ j ∈ active i s t, (i.1.1.get j).2

private theorem deadline {i : Input} {s : Job i → ℕ} (h : cost i s ≤ i.1.2)
    (j : Job i) (hj : 0 < weight i j) : s j + (i.1.1.get j).1 ≤ i.1.2 :=
  (Nat.le_mul_of_pos_left _ hj).trans
    ((Finset.single_le_sum (f := fun k => weight i k * (s k + (i.1.1.get k).1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h)

private theorem load_bound {i : Input} {s : Job i → ℕ}
    (h : ∀ j, load i s (s j) ≤ 2) (t : ℕ) : load i s t ≤ 2 := by
  by_cases he : (active i s t).Nonempty
  · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (active i s t) s he
    have ht := (Finset.mem_filter.mp hj).2.2.1
    apply le_trans _ (h j)
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨hu, hw, _, hk'⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hu, hw, hm k hk, ht.trans_lt hk'⟩
  · simp [load, Finset.not_nonempty_iff_eq_empty.mp he]

private theorem restore {i : Input} (hw : WellFormed i) (s : Job i → ℕ)
    (hc : cost i s ≤ i.1.2) (hl : ∀ j, load i s (s j) ≤ 2) :
    TwoProcessorTaskSizeWeightedCompletionFeasible i := by
  let m := ∑ j : Job i, (i.1.1.get j).1
  let r (j : Job i) := if 0 < weight i j then s j else i.1.2 + j.val * m
  have sep (j k : Job i) (hj : ¬0 < weight i j) (hk : ¬0 < weight i k)
      (h : j < k) : r j + (i.1.1.get j).1 ≤ r k := by
    have hp : (i.1.1.get j).1 ≤ m := Finset.single_le_sum (f := fun a => (i.1.1.get a).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hm := Nat.mul_le_mul_right m (show j.val + 1 ≤ k.val from h)
    rw [Nat.succ_mul] at hm
    simp only [r, ite_eq_right hj, ite_eq_right hk]
    omega
  refine ⟨r, ?_, le_trans (le_of_eq ?_) hc⟩
  · intro t
    let a := Finset.univ.filter fun j => r j ≤ t ∧ t < r j + (i.1.1.get j).1
    change ∑ j ∈ a, (i.1.1.get j).2 ≤ 2
    by_cases ht : t < i.1.2
    · apply le_trans _ (load_bound hl t)
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨hu, h₁, h₂⟩ := Finset.mem_filter.mp hj
      by_cases hp : 0 < weight i j
      · simp only [r, ite_eq_left hp] at h₁ h₂
        exact Finset.mem_filter.mpr ⟨hu, hp, h₁, h₂⟩
      · simp only [r, ite_eq_right hp] at h₁
        omega
    have zero (j) (hj : j ∈ a) : ¬0 < weight i j := by
      intro hp
      have he := (Finset.mem_filter.mp hj).2.2
      simp only [r, ite_eq_left hp] at he
      exact ht (he.trans_le (deadline hc j hp))
    have noLt (j k) (hj : j ∈ a) (hk : k ∈ a) : ¬j < k := by
      intro h
      exact (Nat.not_lt_of_le (Finset.mem_filter.mp hk).2.1)
        ((Finset.mem_filter.mp hj).2.2.trans_le (sep j k (zero j hj) (zero k hk) h))
    by_cases ha : a.Nonempty
    · obtain ⟨j, hj⟩ := ha
      have he : a = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun k hk => le_antisymm (le_of_not_gt (noLt j k hj hk))
          (le_of_not_gt (noLt k j hk hj))⟩
      rw [he, Finset.sum_singleton]
      exact (hw.1 _ (i.1.1.get_mem j)).2
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 < weight i j
    · simp [r, hp]
    · simp [Nat.eq_zero_of_not_pos hp]

private theorem trim {i : Input} (hf : TwoProcessorTaskSizeWeightedCompletionFeasible i) :
    ∃ s : Job i → ℕ, (∀ j, s j ≤ i.1.2) ∧ cost i s ≤ i.1.2 ∧ ∀ j, load i s (s j) ≤ 2 := by
  obtain ⟨r, hr, hc⟩ := hf
  let s (j : Job i) := if 0 < weight i j then r j else 0
  refine ⟨s, ?_, le_trans (le_of_eq ?_) hc, ?_⟩
  · intro j
    unfold s
    split
    · rename_i hp
      exact (Nat.le_add_right _ _).trans (deadline (s := r) hc j hp)
    · exact Nat.zero_le _
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 < weight i j
    · simp [s, hp]
    · simp [Nat.eq_zero_of_not_pos hp]
  · intro j
    apply le_trans _ (hr (s j))
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨hu, hp, h⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hu, by simpa only [show s k = r k from ite_eq_left hp] using h⟩

private def check (z : Input × List ℕ) : Bool :=
  let i := z.1
  let starts := z.2
  decide (starts.length = i.1.1.length) &&
    i.1.1.all (fun a => decide (1 ≤ a.2 ∧ a.2 ≤ 2)) &&
    decide (i.2.length = i.1.1.length) &&
    decide ((i.1.1.mapIdx fun j a => i.2.getD j 0 * (starts.getD j 0 + a.1)).sum ≤ i.1.2) &&
    starts.all fun t => decide ((i.1.1.mapIdx fun j a =>
      let s := starts.getD j 0
      if 0 < i.2.getD j 0 ∧ s ≤ t ∧ t < s + a.1 then a.2 else 0).sum ≤ 2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [List.mapIdx_eq_zipIdx_map]
  fun_prop

private theorem check_iff {i : Input} (s : Job i → ℕ) :
    check (i, List.ofFn s) = true ↔ WellFormed i ∧ cost i s ≤ i.1.2 ∧ ∀ j, load i s (s j) ≤ 2 := by
  simp [check, List.mapIdx_eq_ofFn, List.sum_ofFn, List.mem_ofFn,
    WellFormed, TwoProcessorTaskSizeTotalCompletion.WellFormed, cost, load, active,
    weight, Finset.sum_filter, and_assoc]

private theorem short {i : Input} {s : Job i → ℕ} (hs : ∀ j, s j ≤ i.1.2) :
    (bitEncode (List.ofFn s)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  apply (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.1.1).trans
      ((PolyRaw.length_encode_fst_le i.1).trans (PolyRaw.length_encode_fst_le i)))
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (PolyRaw.length_encode_nat_mono (hs j)).trans
      ((PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i))

end Helpers

/-- **TWO-PROCESSOR TASKS, TOTAL WEIGHTED COMPLETION TIME `P2|size_i|Σw_iC_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeWeightedCompletion_mem_NP :
    twoProcessorTaskSizeWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  have ns := polyCanonical_list polyCanonical_nat
  have ds := polyDecodable_list polyDecodable_nat
  have jobs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have djobs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i : Input =>
      WellFormed i ∧ TwoProcessorTaskSizeWeightedCompletionFeasible i)
      (polyCanonical_prod (polyCanonical_prod jobs polyCanonical_nat) ns)
      (polyDecodable_prod (polyDecodable_prod djobs polyDecodable_nat) ds)
      ns ds ?_ polyCheck ?_ (X * (C 2 * X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [twoProcessorTaskSizeWeightedCompletionDec, hx]
  · intro i l h
    have len : l.length = i.1.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
      exact h.1
    rw [← List.ofFn_get l, List.ofFn_congr len] at h
    obtain ⟨hi, hc, hl⟩ := (check_iff _).mp h
    exact ⟨hi, restore hi _ hc hl⟩
  · rintro i ⟨hi, hf⟩
    obtain ⟨s, hs, hc, hl⟩ := trim hf
    exact ⟨List.ofFn s, (check_iff s).mpr ⟨hi, hc, hl⟩, by simpa using short hs⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
