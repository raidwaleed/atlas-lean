/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing errors at different shell radii

The drop in `r / (r + R)` when `R` doubles controls both tails, without having to choose
a nearest dyadic scale or exclude the origin.
-/

namespace FractalUncertainty

/-- Comparison of a displacement `r` with a shell of radius `R`. For shells well inside
that displacement use the reciprocal ratio. -/
@[expose] public noncomputable def scaleError (r R : ℝ) : ℝ :=
  if r ≤ 6 * R then r / R else R / r

/-- The scale error is nonnegative for nonnegative displacements and radii. -/
public lemma scaleError_nonneg {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) : 0 ≤ scaleError r R := by
  unfold scaleError
  split <;> positivity

private lemma scaleError_drop {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) :
    scaleError r R ≤ 56 * (r / (r + R) - r / (r + 2 * R)) := by
  rw [show r / (r + R) - r / (r + 2 * R) = r * R / ((r + R) * (r + 2 * R)) by
    field_simp; ring, ← mul_div_assoc]
  unfold scaleError
  split
  next h =>
    rw [div_le_div_iff₀ hR (by positivity)]
    calc
      _ ≤ r * ((7 * R) * (8 * R)) := by
        gcongr <;> linarith
      _ = _ := by ring
  next h =>
    have hr' : 0 < r := by linarith
    rw [div_le_div_iff₀ hr' (by positivity)]
    calc
      _ ≤ R * ((7 * r) * (8 * r)) := by
        gcongr <;> linarith
      _ = _ := by ring

/-- For any nonnegative displacement, the sum of the scale errors over any finite set
of nonnegative dyadic indices is at most `56`. -/
public theorem sum_scaleError_le {r : ℝ} (hr : 0 ≤ r) (s : Finset ℕ) :
    ∑ n ∈ s, scaleError r (2 ^ n) ≤ 56 := by
  let A := fun n : ℕ ↦ r / (r + 2 ^ n)
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun n hn ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ scaleError_nonneg hr (by positivity))).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range N, 56 * (A n - A (n + 1)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simpa only [A, pow_succ'] using scaleError_drop hr (by positivity : (0 : ℝ) < 2 ^ n)
    _ = 56 * (A 0 - A N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 56 := by
      have ha : A 0 ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by simp))
      have hb : 0 ≤ A N := by unfold A; positivity
      linarith

end FractalUncertainty
