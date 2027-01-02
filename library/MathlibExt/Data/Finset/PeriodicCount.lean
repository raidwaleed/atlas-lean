/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
`P2M/Sol/S_ModularCurve_CupPairing_exists_isParabolicHom_eq_sub_of_forall_finsum_eq_zero.lean`
(https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2).
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits Mathlib and its respective authors, under the same license.
Adapted portion: `ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic`, with its helper
`Finset.sum_range_mul_of_add_left_eq`.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Counting multiples and periodic predicates in finite ranges

These lemmas compare counts below natural-number bounds. The first counts a predicate supported on
multiples of a positive integer; the second counts a periodic predicate over whole periods.
A periodic sequence in an additive commutative group sums over whole periods to the
number of periods times its sum over one period.

## References

The lemmas `Finset.card_filter_multiples` and `Finset.card_filter_periodic` were moved from
`MathlibExt.NumberTheory.DivisorsShortIntervalCardUnsolvableSqAddPrimePow`, which used them to count
residues for Lemma 4 of Patrick Letendre, *Divisors of an Integer in a Short Interval*,
INTEGERS 26 (2026), Article A115.
The periodic sum lemma was moved from `MathlibExt.NumberTheory.ModularForms.CupPairing.OrbitSum`.
-/

namespace Finset

/-- **Counting on multiples.** If every natural number satisfying `P` is a multiple of positive
`p`, its count below `p * n` equals the count of `P (p * x)` for `x < n`. -/
public theorem card_filter_multiples (p n : ℕ) (hp : 0 < p) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P x → p ∣ x) :
    ((Finset.range (p * n)).filter P).card =
      ((Finset.range n).filter fun x => P (p * x)).card := by
  symm
  apply Finset.card_bij (fun x _ => p * x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hx.1 hp, hx.2⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro x hx
    obtain ⟨hxlt, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨z, rfl⟩ := hP x hxP
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hxP⟩, rfl⟩
    exact (Nat.mul_lt_mul_left hp).mp (Finset.mem_range.mp hxlt)

/-- **Sum over blocks.** If a sequence `F` in an additive commutative monoid satisfies
`F (w + k) = F k` for every `k`, the sum of its first `w * m` terms is `m` copies of the sum of its
first `w` terms. -/
private theorem sum_range_mul_of_add_left_eq {M : Type*} [AddCommMonoid M] {F : ℕ → M} {w : ℕ}
    (hF : ∀ k, F (w + k) = F k) (m : ℕ) :
    ∑ k ∈ Finset.range (w * m), F k = m • ∑ k ∈ Finset.range w, F k := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Nat.mul_succ, add_comm (w * m), sum_range_add, hF, ih, succ_nsmul']

/-- **Counting full periods.** If `P` depends only on the residue modulo positive `n`, its count
below `k * n` is `k` times its count below `n`. -/
public theorem card_filter_periodic (n k : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P (x % n) ↔ P x) :
    ((Finset.range (k * n)).filter P).card = k * ((Finset.range n).filter P).card := by
  have hadd x : P (n + x) ↔ P x := by
    rw [← hP (n + x), ← hP x, Nat.add_mod, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (Nat.mod_lt x hn)]
  simp only [mul_comm k n, card_eq_sum_ones, sum_filter]
  exact sum_range_mul_of_add_left_eq (F := fun x => if P x then 1 else 0)
    (fun x => if_congr (hadd x) rfl rfl) k

end Finset

namespace ModularCurve.CupPairing.OrbitSum

variable {M : Type*} [AddCommGroup M]

/-- **Sum over whole periods.** For a sequence in an additive commutative group with period `w`,
the sum of its first `w * m` terms is `m` copies of the sum of its first `w` terms. -/
public theorem sum_range_mul_of_periodic (F : ℕ → M) (w : ℕ) (hF : ∀ k, F (k + w) = F k) (m : ℕ) :
    ∑ k ∈ Finset.range (w * m), F k = m • ∑ k ∈ Finset.range w, F k :=
  Finset.sum_range_mul_of_add_left_eq (fun k => by rw [add_comm, hF]) m

end ModularCurve.CupPairing.OrbitSum
