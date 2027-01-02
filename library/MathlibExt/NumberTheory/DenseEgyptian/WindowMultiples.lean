/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.HarmonicWindow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiples in an interval of real endpoints

Multiplication by a positive integer rescales the interval exactly. The floor error
in counting is at most one; the reciprocal-mass error is uniform in the multiplier.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

/-- The natural numbers in the half-open real interval `(u,v]` for nonnegative endpoints. -/
@[expose] public noncomputable def integerWindow (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

/-- The multiples of `p` within the natural-number window `(u,v]`. -/
@[expose] public noncomputable def windowMultiples (u v : ℝ) (p : ℕ) : Finset ℕ :=
  (integerWindow u v).filter (p ∣ ·)

/-- Membership in a window with nonnegative endpoints is equivalent to the real inequalities. -/
public theorem mem_integerWindow {u v : ℝ} {n : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    n ∈ integerWindow u v ↔ u < n ∧ (n : ℝ) ≤ v := by
  simp [integerWindow, Nat.floor_lt hu, Nat.le_floor_iff hv]

private def times (p : ℕ) (hp : 0 < p) : ℕ ↪ ℕ := ⟨(p * ·), fun _ _ h ↦ Nat.mul_left_cancel hp h⟩

private theorem multiples_eq_map {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} (hp : 0 < p) :
    windowMultiples u v p = (integerWindow (u / p) (v / p)).map (times p hp) := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  ext n
  rw [windowMultiples, mem_filter, mem_integerWindow hu hv, mem_map]
  constructor
  · rintro ⟨⟨hl, hh⟩, m, rfl⟩
    refine ⟨m, (mem_integerWindow (div_nonneg hu hp₀.le) (div_nonneg hv hp₀.le)).mpr ⟨?_, ?_⟩, rfl⟩
    · apply (div_lt_iff₀ hp₀).mpr; simpa [Nat.cast_mul, mul_comm] using hl
    · apply (le_div_iff₀ hp₀).mpr; simpa [Nat.cast_mul, mul_comm] using hh
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hl, hh⟩ := (mem_integerWindow (div_nonneg hu hp₀.le) (div_nonneg hv hp₀.le)).mp hm
    change (u < ((p * m : ℕ) : ℝ) ∧ ((p * m : ℕ) : ℝ) ≤ v) ∧ p ∣ p * m
    refine ⟨?_, Nat.dvd_mul_right ..⟩
    simpa only [Nat.cast_mul, mul_comm (p : ℝ) m] using
      And.intro ((div_lt_iff₀ hp₀).mp hl) ((le_div_iff₀ hp₀).mp hh)

/-- For nonnegative `u,v` and positive `p`, there are at most `v/p` multiples of `p` in `(u,v]`. -/
public theorem windowMultiples_card_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} (hp : 0 < p) :
    ((windowMultiples u v p).card : ℝ) ≤ v / p := by
  rw [multiples_eq_map hu hv hp, card_map, integerWindow, Nat.card_Ioc]
  exact (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ..) |>.trans
    (Nat.floor_le (div_nonneg hv (Nat.cast_nonneg _)))

/-- For `0 ≤ u ≤ v`, the number of naturals in `(u,v]` differs from `v − u` by at most one. -/
public theorem integerWindow_card_error {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |((integerWindow u v).card : ℝ) - (v - u)| ≤ 1 := by
  rw [integerWindow, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono huv)]
  have h₁ := Nat.floor_le hu
  have h₂ := Nat.floor_le (hu.trans huv)
  have h₃ := Nat.lt_floor_add_one u
  have h₄ := Nat.lt_floor_add_one v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `0 ≤ u ≤ v` and `0 < p`, the number of multiples of `p` in `(u,v]` differs from
`(v − u) / p` by at most one. -/
public theorem windowMultiples_card_error {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) {p : ℕ}
    (hp : 0 < p) : |((windowMultiples u v p).card : ℝ) - (v - u) / p| ≤ 1 := by
  rw [multiples_eq_map hu (hu.trans huv) hp, card_map, sub_div]
  exact integerWindow_card_error (div_nonneg hu (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right huv (Nat.cast_nonneg _))

/-- For `0 < u ≤ v` and `0 < p`, the reciprocal sum of the multiples of `p` in `(u,v]` differs
from `(log v − log u) / p` by at most `4 / u`. -/
public theorem windowMultiples_mass_error {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {p : ℕ}
    (hp : 0 < p) : |(∑ n ∈ windowMultiples u v p, (1 : ℝ) / n) - (log v - log u) / p| ≤ 4 / u := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have he := harmonic_interval_error (div_pos hu hp₀) (div_le_div_of_nonneg_right huv hp₀.le)
  rw [log_div (hu.trans_le huv).ne' hp₀.ne', log_div hu.ne' hp₀.ne', sub_sub_sub_cancel_right] at he
  rw [multiples_eq_map hu.le (hu.trans_le huv).le hp, sum_map]
  have hsum : (∑ n ∈ integerWindow (u / p) (v / p), (1 : ℝ) / (times p hp n : ℕ)) =
      (∑ n ∈ integerWindow (u / p) (v / p), (1 : ℝ) / n) / p := by
    rw [sum_div]; apply sum_congr rfl
    intro n _; change 1 / ((p * n : ℕ) : ℝ) = _
    rw [Nat.cast_mul]; ring
  rw [hsum, ← sub_div, abs_div, abs_of_pos hp₀]
  exact (div_le_div_of_nonneg_right he hp₀.le).trans_eq (by field_simp)

end MathlibExt.NumberTheory.DenseEgyptian
