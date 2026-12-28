/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.PrimeRemoved
public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerThreshold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accounting for proper prime powers

The cutoff window and the discarded large-prime multiples are disjoint. The remaining
exceptions can be counted from above, with overlaps, using the nonprime von Mangoldt mass.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_apply vonMangoldt_nonneg)

/-- Members of `(u,x]` all of whose prime-power divisors are at most the large cutoff. -/
@[expose] public noncomputable def cutoffWindow (u x : ℝ) : Finset ℕ :=
  (integerWindow u x).filter (· ∣ ⌊largePowerCutoff x⌋₊.lcmUpto)

/-- The remainder of `(u,x]` after the cutoff window and all large-prime multiples are removed. -/
@[expose] public noncomputable def properExceptions (u x : ℝ) : Finset ℕ :=
  integerWindow u x \ (cutoffWindow u x ∪ primeRemoved u x)

private theorem disjoint_cutoff_prime {u x : ℝ} (hz : 1 ≤ largePowerCutoff x) :
    Disjoint (cutoffWindow u x) (primeRemoved u x) := by
  apply disjoint_left.mpr
  intro n hn hprime
  obtain ⟨p, hp, hm⟩ := mem_biUnion.mp hprime
  have hp₁ := (mem_filter.mp hp).2
  have ht := (dvd_lcmUpto_iff (Nat.le_floor (by simpa using hz) : 1 ≤ ⌊largePowerCutoff x⌋₊)).mp
    (mem_filter.mp hn).2 p hp₁.isPrimePow (mem_filter.mp hm).2
  exact ht.not_gt (mem_Ioc.mp (mem_filter.mp hp).1).1

private theorem union_subset_window (u x : ℝ) : cutoffWindow u x ∪ primeRemoved u x ⊆
    integerWindow u x := by
  apply union_subset (filter_subset ..)
  exact biUnion_subset.mpr fun _ _ ↦ filter_subset ..

/-- The cardinalities of the cutoff set, the prime multiples and the exceptions sum to
the window cardinality, provided the cutoff is at least one. -/
public theorem cutoff_partition_card {u x : ℝ} (hz : 1 ≤ largePowerCutoff x) :
    (cutoffWindow u x).card + (primeRemoved u x).card + (properExceptions u x).card =
      (integerWindow u x).card := by
  rw [← card_union_of_disjoint (disjoint_cutoff_prime hz), add_comm]
  exact card_sdiff_add_card_eq_card (union_subset_window ..)

/-- Summing an additive weight over the three disjoint pieces recovers its sum on the window. -/
public theorem cutoff_partition_sum {u x : ℝ} (hz : 1 ≤ largePowerCutoff x) (f : ℕ → ℝ) :
    (∑ n ∈ cutoffWindow u x, f n) + (∑ n ∈ primeRemoved u x, f n) +
      (∑ n ∈ properExceptions u x, f n) = ∑ n ∈ integerWindow u x, f n := by
  rw [← sum_union (disjoint_cutoff_prime hz), add_comm]
  exact sum_sdiff (union_subset_window ..)

private theorem exceptions_bound {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hz : 1 ≤ largePowerCutoff x) :
    ((properExceptions u x).card : ℝ) ≤ (x / log 2) * ((psi x - theta x) / largePowerCutoff x) := by
  let z := largePowerCutoff x
  let I := Ioc ⌊z⌋₊ ⌊x⌋₊
  let D := I.filter (fun q ↦ IsPrimePow q ∧ ¬q.Prime)
  have hN : 0 < ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
  have hsub : properExceptions u x ⊆ D.biUnion (windowMultiples u x) := by
    intro n hn
    obtain ⟨hw, hcut⟩ := Finset.mem_sdiff.mp hn
    have hnd : ¬n ∣ ⌊z⌋₊.lcmUpto := fun h ↦ hcut (mem_union_left _ (mem_filter.mpr ⟨hw, h⟩))
    rw [dvd_lcmUpto_iff hN] at hnd
    push Not at hnd
    obtain ⟨q, hq, hd, hl⟩ := hnd
    have hn₀ : 0 < n := (mem_Ioc.mp hw).1.trans_le' (Nat.zero_le _)
    have hqn := Nat.le_of_dvd hn₀ hd
    have hI : q ∈ I := mem_Ioc.mpr ⟨hl, hqn.trans (mem_Ioc.mp hw).2⟩
    have hmem : n ∈ windowMultiples u x q := mem_filter.mpr ⟨hw,hd⟩
    have hnp : ¬q.Prime := fun hp ↦ hcut (mem_union_right _ (mem_biUnion.mpr
      ⟨q, mem_filter.mpr ⟨hI, hp⟩, hmem⟩))
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hI,hq,hnp⟩, hmem⟩
  have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
  calc
    _ ≤ ∑ q ∈ D, ((windowMultiples u x q).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ q ∈ D, (x / log 2) * (vonMangoldt q / q) := by
      apply sum_le_sum
      intro q hq
      have hpp := (mem_filter.mp hq).2.1
      have h₂ : log 2 ≤ vonMangoldt q := by
        rw [vonMangoldt_apply, ite_eq_left hpp]
        exact log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime hpp.ne_one).two_le)
      have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr hpp.pos
      refine (windowMultiples_card_le hu hx.le hpp.pos).trans ?_
      have H := mul_le_mul_of_nonneg_left h₂ hx.le
      exact (div_le_div_of_nonneg_right ((le_div_iff₀ hlog).mpr H) hq₀.le).trans_eq (by ring)
    _ = (x / log 2) * ∑ q ∈ D, vonMangoldt q / q := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hx.le hlog.le)
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦
        div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))).trans
          (scaled_nonprime_weight (x := x) (zero_lt_one.trans_le hz)).2
      intro q hq; exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩

/-- Uniformly in the nonnegative lower endpoint, the exceptional cardinality is eventually
at most `(2 / log 2) x / log x`. -/
public theorem eventually_exception_count : ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
    ((properExceptions u x).card : ℝ) ≤ (2 / log 2) * (x / log x) := by
  filter_upwards [tendsto_largePowerCutoff.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ),
    eventually_proper_power_error] with x hz hx he
  intro u hu
  have h := mul_le_mul_of_nonneg_left he (div_nonneg hx.le (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  exact (exceptions_bound hu hx hz).trans (h.trans_eq (by ring))

end MathlibExt.NumberTheory.DenseEgyptian
