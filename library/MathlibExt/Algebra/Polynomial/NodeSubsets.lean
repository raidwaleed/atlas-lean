/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Subset sums for rational interpolation
-/

open Finset Polynomial

namespace MathlibExt

variable {K : Type*} [Field K]

open Classical in
/-- The numerator sum of order `j` for node set `s` and values `y`. Each `j`-element
subset `U` contributes the monic product of `X - C u` over `U`, scaled by the product
over the remaining nodes `v` of `y v` divided by the product of `v - u` over `U`. -/
@[expose] public noncomputable def interpolationNumeratorSum (s : Finset K) (y : K → K)
    (j : ℕ) : K[X] :=
  ∑ U ∈ s.powersetCard j, (∏ u ∈ U, (X - C u)) * C (∏ v ∈ s \ U, y v / ∏ u ∈ U, (v - u))

open Classical in
/-- For `l + 1` distinct nodes in a field and `j ≤ l`, every divisor in the numerator
sum is nonzero. At order zero the sum is the constant product of the prescribed values,
which need not be nonzero. The size and order bounds specify the interpolation range but
are not needed for disjointness of `U` and `s \ U` or for the empty product convention. -/
public theorem numerator_subset_divisors_nonzero (l j : ℕ) (s : Finset K) (y : K → K)
    (_hs : s.card = l + 1) (_hj : j ≤ l) :
    (∀ U ∈ s.powersetCard j, ∀ v ∈ s \ U, (∏ u ∈ U, (v - u)) ≠ 0) ∧
      (j = 0 → interpolationNumeratorSum s y j = C (∏ v ∈ s, y v)) := by
  constructor
  · intro U _ v hv
    exact prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hu (mem_sdiff.mp hv).2).symm
  · rintro rfl
    simp [interpolationNumeratorSum, powersetCard_zero]

open Classical in
/-- For `l + 1` distinct nodes in a field and `j ≤ l`, the numerator sum at each node
`x` equals `y x` times the denominator sum at `x`. The latter uses subsets of size `l - j`
and factors `v - x`. Neither the data nor the denominator value need be nonzero. -/
public theorem node_subset_interpolation_identity (l j : ℕ) (s : Finset K) (y : K → K)
    (hs : s.card = l + 1) (hj : j ≤ l) :
    let B := ∑ V ∈ s.powersetCard (l - j), (∏ v ∈ V, ((C v - X) * C (y v))) *
      C ((∏ v ∈ V, ∏ u ∈ s \ V, (v - u))⁻¹)
    ∀ x ∈ s, (interpolationNumeratorSum s y j).eval x = y x * B.eval x := by
  intro B x hx
  -- Only subsets avoiding x can contribute to either evaluation.
  have skip (k : ℕ) (f : Finset K → K) (hf : ∀ U, x ∈ U → f U = 0) :
      ∑ U ∈ s.powersetCard k, f U = ∑ U ∈ (s.erase x).powersetCard k, f U := by
    refine (sum_subset (powersetCard_mono (erase_subset x s)) ?_).symm
    intro U hU h
    obtain ⟨hUs, hcard⟩ := mem_powersetCard.mp hU
    apply hf
    by_contra hxU
    exact h (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hUs, hxU⟩, hcard⟩)
  have compl_mem {k : ℕ} {U : Finset K} (hU : U ∈ (s.erase x).powersetCard k) :
      s.erase x \ U ∈ (s.erase x).powersetCard (l - k) := by
    obtain ⟨hUs, hcard⟩ := mem_powersetCard.mp hU
    exact mem_powersetCard.mpr ⟨sdiff_subset, by
      rw [card_sdiff_of_subset hUs, card_erase_of_mem hx, hs, Nat.add_sub_cancel, hcard]⟩
  simp only [interpolationNumeratorSum, B, eval_finsetSum, eval_mul, eval_prod, eval_C,
    eval_sub, eval_X]
  rw [skip j, skip (l - j), Finset.mul_sum]
  · -- Pair U with its complement in the nodes other than x.
    refine sum_nbij' (fun U => s.erase x \ U) (fun V => s.erase x \ V)
      (fun _ h => compl_mem h) (fun _ h => by simpa only [Nat.sub_sub_self hj] using compl_mem h)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1) ?_
    intro U hU
    obtain ⟨hUs, hxU⟩ := subset_erase.mp (mem_powersetCard.mp hU).1
    have hx' := mem_sdiff.mpr ⟨hx, hxU⟩
    have hden := (numerator_subset_divisors_nonzero l j s y hs hj).1 U
      (powersetCard_mono (erase_subset x s) hU) x hx'
    rw [← mul_prod_erase (s \ U) _ hx', ← mul_assoc, mul_div_cancel₀ _ hden,
      erase_sdiff_comm, ← div_eq_mul_inv, ← prod_div_distrib]
    refine congrArg (y x * ·) (prod_congr rfl ?_)
    intro v hv
    rw [sdiff_erase hx, Finset.sdiff_sdiff_eq_self hUs, prod_insert hxU,
      mul_div_mul_left _ _ (sub_ne_zero.mpr (mem_erase.mp hv).1)]
  · intro U h
    rw [prod_eq_zero h (by simp), zero_mul]
  · intro V h
    rw [prod_eq_zero h (by simp), zero_mul]

end MathlibExt
