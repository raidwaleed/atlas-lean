/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# The full-length case for unit cofactor residues

As long as not all residues have been reached, adding a unit as a possible new
summand increases the count. An invariant set containing zero would contain all
nonnegative multiples of that unit, which already exhausts the cyclic group.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private def reached (n : ℕ) (M : Finset ℕ) : Finset (ZMod n) :=
  M.powerset.image fun U : Finset ℕ ↦ ∑ m ∈ U, (m : ZMod n)⁻¹

private theorem mem_reached {n : ℕ} {a : ZMod n} {M : Finset ℕ} : a ∈ reached n M ↔
    ∃ U ⊆ M, ∑ m ∈ U, (m : ZMod n)⁻¹ = a := by simp [reached]

private theorem count_reached (n : ℕ) [NeZero n] (M : Finset ℕ) (hcop : ∀ m ∈ M, m.Coprime n) :
    reached n M = univ ∨ M.card < (reached n M).card := by
  induction M using Finset.induction_on with
  | empty => exact Or.inr (by simp [reached])
  | @insert m M hm ih =>
    let A := reached n M
    let B := reached n (insert m M)
    have hsub : A ⊆ B := by
      intro x hx
      obtain ⟨U, hU, he⟩ := mem_reached.mp hx
      exact mem_reached.mpr ⟨U, hU.trans (subset_insert ..), he⟩
    by_cases hB : B = univ
    · exact Or.inl hB
    right
    have hA : A ≠ univ := fun he ↦ hB (eq_univ_iff_forall.mpr fun x ↦ hsub (he ▸ mem_univ x))
    have hcount : M.card < A.card := (ih fun i hi ↦ hcop i (mem_insert_of_mem hi)).resolve_left hA
    have hgrow : A.card < B.card := by
      by_contra! hle
      have hsame : A = B := eq_of_subset_of_card_le hsub hle
      have hshift {a : ZMod n} (ha : a ∈ A) : a + (m : ZMod n)⁻¹ ∈ A := by
        obtain ⟨U, hU, he⟩ := mem_reached.mp ha
        rw [hsame]
        apply mem_reached.mpr
        exact ⟨insert m U, insert_subset_insert _ hU, by rw [sum_insert (fun h ↦ hm (hU h)), he,
          add_comm]⟩
      have hmult (j : ℕ) : (j : ZMod n) * (m : ZMod n)⁻¹ ∈ A := by
        induction j with
        | zero => simpa only [Nat.cast_zero, zero_mul] using
                    (mem_reached.mpr ⟨∅, empty_subset M, sum_empty⟩ : (0 : ZMod n) ∈ A)
        | succ j ihj => simpa only [Nat.cast_succ, add_mul, one_mul] using hshift ihj
      have hunit : IsUnit (m : ZMod n) := by
        rw [← ZMod.coe_unitOfCoprime m (hcop m (mem_insert_self ..))]
        exact Units.isUnit _
      apply hA (eq_univ_iff_forall.mpr ?_)
      intro x
      simpa only [ZMod.natCast_zmod_val, mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one] using
        hmult (x * (m : ZMod n)).val
    rw [card_insert_of_notMem hm]
    exact lt_of_le_of_lt (Nat.succ_le_of_lt hcount) hgrow

/-- If `n` is nonzero and at least `n` cofactors are available, all coprime to `n`,
every residue is the sum of the inverses of a subset of those cofactors. -/
public theorem exists_inverse_subset_of_card_ge (n : ℕ) [NeZero n] (M : Finset ℕ)
    (hc : n ≤ M.card) (hcop : ∀ m ∈ M, m.Coprime n) (a : ZMod n) :
    ∃ U ⊆ M, ∑ m ∈ U, (m : ZMod n)⁻¹ = a := by
  apply mem_reached.mp
  have h : (reached n M).card ≤ n := by simpa only [ZMod.card] using card_le_univ (reached n M)
  have hall := (count_reached n M hcop).resolve_right (not_lt_of_ge (h.trans hc))
  rw [hall]
  exact mem_univ _

end MathlibExt.NumberTheory.DenseEgyptian
