/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.SquarefreeArithmeticProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squarefree smooth integers in a dyadic interval

At the trivial smoothness cutoff `x`, the density bound follows from the asymptotic
count for squarefree integers in the progression of modulus one.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Finset Asymptotics

/-- Squarefree integers in `(x/2, x]` with largest prime factor at most `z`. -/
@[expose] public noncomputable def smoothSquarefreeBlock (x z : ℝ) : Finset ℕ :=
  (Ioc ⌊x / 2⌋₊ ⌊x⌋₊).filter fun n ↦ Squarefree n ∧ (n.maxPrimeFac : ℝ) ≤ z

/-- Membership in the dyadic block, for nonnegative `x`. -/
public theorem mem_smoothSquarefreeBlock {x z : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ smoothSquarefreeBlock x z ↔
      (x / 2 < n ∧ (n : ℝ) ≤ x) ∧ Squarefree n ∧ (n.maxPrimeFac : ℝ) ≤ z := by
  simp [smoothSquarefreeBlock, Nat.floor_lt (show 0 ≤ x / 2 by linarith), Nat.le_floor_iff hx]

private noncomputable def sqPrefix (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Squarefree

private theorem sqPrefix_equiv :
    (fun x : ℝ ↦ ((sqPrefix x).card : ℝ)) ~[atTop] (fun x ↦ (6 / Real.pi ^ 2) * x) := by
  simpa [sqPrefix, Int.modEq_one] using
    MetaMathlibExt.squarefree_count_arithmeticProgression_isEquivalent 0 1 (by decide) (by simp)

private theorem block_at_full_cutoff {x : ℝ} (hx : 0 ≤ x) :
    smoothSquarefreeBlock x x = sqPrefix x \ sqPrefix (x / 2) := by
  ext n
  have hmfac : (n.maxPrimeFac : ℝ) ≤ n := Nat.cast_le.mpr Nat.maxPrimeFac_le
  have hh : 0 ≤ x / 2 := by linarith
  simp only [mem_smoothSquarefreeBlock hx, sqPrefix, Finset.mem_sdiff, mem_filter, mem_Icc,
    Nat.le_floor_iff hx, Nat.le_floor_iff hh]
  constructor
  · rintro ⟨⟨hn, hnx⟩, hsq, _⟩
    exact ⟨⟨⟨Nat.cast_pos.mp (hh.trans_lt hn), hnx⟩, hsq⟩, fun h ↦ hn.not_ge h.1.2⟩
  · rintro ⟨⟨⟨hn, hnx⟩, hsq⟩, h⟩
    exact ⟨⟨lt_of_not_ge fun he ↦ h ⟨⟨hn, he⟩, hsq⟩, hnx⟩, hsq, hmfac.trans hnx⟩

/-- With cutoff `x`, the dyadic block eventually contains at least `(6 / π²) x / 4`
squarefree integers. -/
public theorem eventually_card_full_squarefree_block : ∀ᶠ x : ℝ in atTop,
    ((6 / Real.pi ^ 2) / 4) * x ≤ ((smoothSquarefreeBlock x x).card : ℝ) := by
  let C := 6 / Real.pi ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have herr := sqPrefix_equiv.isLittleO.bound (show 0 < (1 / 8 : ℝ) by norm_num)
  have ht : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ), herr, ht.eventually herr] with x hx h₁ h₂
  have hh : x / 2 ≤ x := by linarith
  have hs : sqPrefix (x / 2) ⊆ sqPrefix x := by
    intro n hn
    obtain ⟨⟨hn₁, hn₂⟩, hsq⟩ := (show (1 ≤ n ∧ n ≤ ⌊x / 2⌋₊) ∧ Squarefree n by
      simpa [sqPrefix] using hn)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₁, hn₂.trans (Nat.floor_mono hh)⟩, hsq⟩
  rw [block_at_full_cutoff hx, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  change ‖((sqPrefix x).card : ℝ) - C * x‖ ≤ 1 / 8 * ‖C * x‖ at h₁
  change ‖((sqPrefix (x / 2)).card : ℝ) - C * (x / 2)‖ ≤ 1 / 8 * ‖C * (x / 2)‖ at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC.le hx), abs_le] at h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * (x / 2)),
    abs_le] at h₂
  change C / 4 * x ≤ _
  linarith [mul_nonneg hC.le hx]

end MathlibExt.NumberTheory.DenseEgyptian
