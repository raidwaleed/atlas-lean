/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CharacterDamping
public import MathlibExt.NumberTheory.DenseEgyptian.FourPrimeDivisors
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small phases among the four-prime cofactors

A cofactor with a small signed representative divides one of a short interval of
nonzero integers `n s + h`. Counting all four-prime divisors in those buckets bounds
the number of exceptions without a uniqueness assumption on their assignments.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

private theorem bucket {n : ℕ} [NeZero n] (h : ZMod n) {m : ℕ} {B d : ℝ}
    (hc : m.Coprime n) (hm : (m : ℝ) ≤ B) (hd : phaseDistance (h * (m : ZMod n)⁻¹) ≤ d) :
    ∃ s : ℤ, |(s : ℝ)| ≤ B * d + 1 ∧ m ∣ ((n : ℤ) * s + h.val).natAbs := by
  let r := (h * (m : ZMod n)⁻¹).valMinAbs
  have hn₀ := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n)
  have hunit := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime m n).mpr hc)
  have hzero : (((m : ℤ) * r - (h.val : ℤ) : ℤ) : ZMod n) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, r, ZMod.coe_valMinAbs,
      ZMod.natCast_zmod_val]
    rw [mul_left_comm, hunit, mul_one, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hreal : (m : ℝ) * r - h.val = (n : ℝ) * s := by exact_mod_cast hs
  have hr : |(r : ℝ)| ≤ d * n := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (div_le_iff₀ hn₀).mp hd
  have hv : (h.val : ℝ) ≤ n := Nat.cast_le.mpr h.val_lt.le
  refine ⟨s, (le_of_mul_le_mul_left ?_ hn₀), (Int.natCast_dvd.mp ?_)⟩
  · calc
      (n : ℝ) * |(s : ℝ)| = |(m : ℝ) * r - h.val| := by rw [hreal, abs_mul, abs_of_pos hn₀]
      _ ≤ |(m : ℝ) * r| + |(h.val : ℝ)| := abs_sub _ _
      _ ≤ B * (d * n) + n := by
        simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h.val)]
        exact add_le_add (mul_le_mul hm hr (abs_nonneg _) ((Nat.cast_nonneg _).trans hm)) hv
      _ = _ := by ring
  · exact ⟨r, by linarith only [hs]⟩

private theorem bucket_value {n : ℕ} [NeZero n] {h : ZMod n} (hh : h ≠ 0) {T : ℕ}
    (hT : T + 1 ≤ n) {s : ℤ} (hs : s ∈ Icc (-(T : ℤ)) (T : ℤ)) :
    let t := ((n : ℤ) * s + h.val).natAbs
    0 < t ∧ t ≤ n ^ 2 := by
  have hne : (n : ℤ) * s + h.val ≠ 0 := by
    intro he
    apply hh
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val, Int.cast_zero] using congrArg (fun z : ℤ ↦ (z : ZMod n)) he
  have hsa : s.natAbs ≤ T := by
    have ha := abs_le.mpr (mem_Icc.mp hs)
    rw [← Int.natCast_natAbs] at ha
    exact_mod_cast ha
  refine ⟨Int.natAbs_pos.mpr hne, ?_⟩
  calc
    _ ≤ ((n : ℤ) * s).natAbs + (h.val : ℤ).natAbs := Int.natAbs_add_le ..
    _ = n * s.natAbs + h.val := by rw [Int.natAbs_mul]; rfl
    _ ≤ n * T + n := Nat.add_le_add (Nat.mul_le_mul_left n hsa) h.val_lt.le
    _ = n * (T + 1) := by ring
    _ ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left n hT

/-- Let `n ≠ 0`, `h ≠ 0` modulo `n`, and `B, d ≥ 0` with `B * d + 1 ≤ n - 1`.
Suppose each `m ∈ M` is a squarefree four-prime product with `m.Coprime n` and `(m : ℝ) ≤ B`.
The cardinality of `M` filtered to `phaseDistance (h * m⁻¹) ≤ d` is at most
`(2 * (B * d + 1) + 1) * (81 * (log n)^4)`. -/
public theorem small_phase_count {n : ℕ} [NeZero n] (h : ZMod n) (hh : h ≠ 0)
    (M : Finset ℕ) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (hbnd : B * d + 1 ≤ (n : ℝ) - 1)
    (hM : ∀ m ∈ M, FourPrimeProduct m ∧ m.Coprime n ∧ (m : ℝ) ≤ B) :
    (((M.filter fun m : ℕ ↦ phaseDistance (h * (m : ZMod n)⁻¹) ≤ d).card : ℕ) : ℝ) ≤
      (2 * (B * d + 1) + 1) * (81 * (log n)^4) := by
  let T := ⌊B*d+1⌋₊
  let I := Icc (-(T : ℤ)) (T : ℤ)
  let D := fun s : ℤ ↦ M.filter (· ∣ ((n : ℤ) * s + h.val).natAbs)
  let A := M.filter (fun m : ℕ ↦ phaseDistance (h * (m : ZMod n)⁻¹) ≤ d)
  have hT : (T : ℝ) ≤ B*d+1 := Nat.floor_le (by positivity)
  have hT₁ : T+1 ≤ n := by exact_mod_cast (show (T : ℝ)+1 ≤ n by linarith)
  have hsub : A ⊆ I.biUnion D := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    obtain ⟨s, hs, hdiv⟩ := bucket h (hM m hm₁).2.1 (hM m hm₁).2.2 hm₂
    have ha : s.natAbs ≤ T := by
      apply Nat.le_floor
      simpa only [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] using hs
    have hia : |s| ≤ (T : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha
    exact mem_biUnion.mpr ⟨s, mem_Icc.mpr (abs_le.mp hia), mem_filter.mpr ⟨hm₁, hdiv⟩⟩
  have hcnt : I.card = 2*T+1 := by dsimp [I]; rw [Int.card_Icc]; omega
  calc
    (A.card : ℝ) ≤ ∑ s ∈ I, ((D s).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ I, 81 * (log n)^4 := by
      apply sum_le_sum
      intro s hs
      obtain ⟨ht, htn⟩ := bucket_value hh hT₁ hs
      exact four_prime_divisor_bound ht htn M fun m hm ↦ (hM m hm).1
    _ = ((2*T+1 : ℕ) : ℝ) * (81 * (log n)^4) := by simp [hcnt]
    _ ≤ _ := by push_cast; gcongr

end MathlibExt.NumberTheory.DenseEgyptian
