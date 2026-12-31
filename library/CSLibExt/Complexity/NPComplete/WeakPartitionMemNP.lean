/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# WEAK PARTITION belongs to NP

On decoded lists of sizes and tags, the verifier checks that every size is positive and that
positions tagged `1` and positions tagged `2` have the same positive total size. Other tags and
missing tags select neither side. The sides are disjoint because each position has at most one tag.

Given two disjoint nonempty sets of positions with equal sums in a list of positive sizes,
completeness assigns tags `1` and `2` to those sets and `0` elsewhere. This gives an accepted
witness of encoded length at most five times the length of the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def side (as tags : List ℕ) (k : ℕ) : Finset (Fin as.length) :=
  Finset.univ.filter fun i => tags.getD i 0 = k

private def total (as tags : List ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ side as tags k, as.get i

private def check (z : List ℕ × List ℕ) : Bool :=
  z.1.all (fun a => decide (0 < a)) &&
    decide (0 < total z.1 z.2 1 ∧ total z.1 z.2 1 = total z.1 z.2 2)

attribute [local fun_prop] PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  have total_eq (as tags : List ℕ) (k : ℕ) :
      total as tags k = (as.zipIdx.map fun p => if tags.getD p.2 0 = k then p.1 else 0).sum := by
    rw [total, side, Finset.sum_filter, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  unfold check
  simp only [total_eq]
  fun_prop

private theorem sound (as tags : List ℕ) (h : check (as, tags) = true) :
    WellFormed as ∧ WeakPartitionFeasible as := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, total] at h
  obtain ⟨hw, hp, he⟩ := h
  refine ⟨hw, side as tags 1, side as tags 2, Finset.disjoint_filter.mpr ?_,
    Finset.nonempty_of_sum_ne_zero hp.ne', Finset.nonempty_of_sum_ne_zero (f := as.get) ?_, he⟩
  · intro i _ h₁ h₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · exact he ▸ hp.ne'

private theorem complete (as : List ℕ) (h : WellFormed as ∧ WeakPartitionFeasible as) :
    ∃ tags, check (as, tags) = true ∧ (bitEncode tags).length ≤ 5 * (bitEncode as).length := by
  obtain ⟨hw, A, B, hd, hA, -, he⟩ := h
  let tags := List.ofFn fun i => if i ∈ A then 1 else if i ∈ B then 2 else 0
  refine ⟨tags, ?_, ?_⟩
  · have h₁ : side as tags 1 = A := by
      ext i
      simp [side, tags, ite_eq_iff]
    have h₂ : side as tags 2 = B := by
      ext i
      have hi : i ∈ B → i ∉ A := fun hb => Finset.disjoint_right.mp hd hb
      simpa [side, tags, ite_eq_iff] using hi
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, total, h₁, h₂]
    exact ⟨hw, Finset.sum_pos (fun i _ => hw _ (List.get_mem as i)) hA, he⟩
  · refine (PolyRaw.length_encode_list_le tags 2 ?_).trans ?_
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      split_ifs <;> decide
    · rw [show tags.length = as.length from List.length_ofFn, Nat.mul_comm 5]
      exact Nat.mul_le_mul_right _ (PolyRaw.length_le_encode_list as)

/-- **WEAK PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem weakPartition_mem_NP :
    weakPartitionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) (P := fun as => WellFormed as ∧ WeakPartitionFeasible as)
    ?_ polyCheck sound (Polynomial.C 5 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := List ℕ) x <;> simp [weakPartitionDec, h]
  · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using complete

end MetaMathlibExt.Complexity.NPComplete.WeakPartition
