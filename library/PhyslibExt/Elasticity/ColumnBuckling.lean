/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.Wirtinger

/-!
# Column buckling: explicit eigenpairs and the pinned-pinned threshold

## i. Overview

Explicit eigenfunctions of the fourth-order Euler column equation
`EI * w'''' + P * w'' = 0` for columns of length `L` with flexural
rigidity `EI` under axial load `P`, verified together with their support
conditions. These are single explicit eigenpairs: no lowest-mode,
completeness, or global-minimum claim over a space of admissible
displacements is made here.

Section C is the pinned-pinned energy threshold. For a `C^2` deflection
represented on `[0, L]` by derivative fields `w'` and `w''` and vanishing
at both ends, the slope energy obeys
`∫ (w')^2 ≤ (L / π)^2 * ∫ (w'')^2`; hence the quadratic energy is
positive below the Euler load `π^2 * EI / L^2` for deflections that are
nonzero somewhere on the interval. The pinned sine mode gives equality
at that load and negative quadratic energy above it.

## ii. Key results

- `Elasticity.clampedClamped_eigenpair`: for positive flexural
  rigidity, `w = 1 - cos (2πx / L)` at `P = 4π²EI / L²` satisfies the
  column equation and the clamped conditions `w = w' = 0` at both
  ends, with midspan value `2`
  (`Elasticity.clampedClampedMode_midspan`). The unrestricted algebraic
  identity behind it, valid for every real `EI`, is
  `Elasticity.clampedClamped_columnEquation`.
- `Elasticity.clampedFree_eigenpair`: for positive flexural rigidity,
  `w = 1 - cos (πx / (2L))` at `P = π²EI / (4L²)` satisfies the column
  equation with the clamped-free support and natural conditions, with
  tip value `1` (`Elasticity.clampedFreeMode_tip`).
- `Elasticity.integral_deriv_sq_le`: for a pinned-pinned deflection
  vanishing at both ends, `∫ (w')^2 ≤ (L / π)^2 * ∫ (w'')^2`.
- `Elasticity.quadratic_energy_pos_of_lt`: below `π^2 * EI / L^2`, every
  such deflection that is nonzero somewhere on `[0, L]` has strictly
  positive quadratic energy; `pinnedMode_energy_eq_zero` and
  `pinnedMode_energy_neg` evaluate the sine mode at and above the load.

## iii. Table of contents

- A. The clamped-clamped mode
- B. The clamped-free mode
- C. The pinned-pinned energy threshold

## iv. References

- J. E. Shigley, C. R. Mischke, *Mechanical Engineering Design*
  (McGraw-Hill): columns and the Euler column formula, including
  end-condition-dependent effective lengths; the fixed-fixed (both ends
  clamped) case has theoretical effective-length factor `K = 1/2`, so
  the first fixed-fixed buckling load is `4π²EI / L²`, matching the
  eigenpair verified here. The pinned-pinned case has `K = 1`, giving the
  threshold `π^2 * EI / L^2` used in Section C. Authorship across editions changes
  (Shigley-Mischke 6th ed., c2001; later editions add Budynas and
  Nisbett), so the title and original authors are cited without an
  edition claim.
- The derivative computations use `Real.hasDerivAt_sin`,
  `Real.hasDerivAt_cos`, and Mathlib's `iteratedDeriv` API.

## A. The clamped-clamped mode

-/

@[expose] public section

namespace Elasticity

/-- The clamped-clamped column mode `w(x) = 1 - cos (2πx / L)` on a column
of length `L`. This is one explicit buckling eigenfunction; nothing here
claims it is the lowest mode or part of a complete set. -/
noncomputable def clampedClampedMode (L : ℝ) (x : ℝ) : ℝ :=
  1 - Real.cos (2 * Real.pi * x / L)

/-- For real `c` and `L`, the phase `x ↦ c * x / L` has derivative `c / L` everywhere. -/
private lemma hasDerivAt_phase (c L x : ℝ) :
    HasDerivAt (fun y : ℝ => c * y / L) (c / L) x :=
  (hasDerivAt_const_mul (x := x) c).div_const L

/-- For real `c` and `L ≠ 0` and a positive integer `n`, the `n`-th derivative of
`x ↦ 1 - cos (c * x / L)` is `-(c / L) ^ n` times that of cosine at `c * x / L`. -/
private lemma iteratedDeriv_one_sub_cos {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L ≠ 0) (c x : ℝ) :
    iteratedDeriv n (fun y => 1 - Real.cos (c * y / L)) x =
      -((c / L) ^ n * iteratedDeriv n Real.cos (c * x / L)) := by
  have hphase (y : ℝ) : c * y / L = c / L * y := by field_simp
  simp_rw [hphase]
  rw [iteratedDeriv_const_sub hn, iteratedDeriv_neg, iteratedDeriv_comp_const_mul Real.contDiff_cos]

/-- The clamped-clamped mode vanishes at the left support. -/
lemma clampedClampedMode_zero (L : ℝ) : clampedClampedMode L 0 = 0 := by
  simp [clampedClampedMode]

/-- For `L ≠ 0`, the clamped-clamped mode vanishes at the right support `x = L`. -/
lemma clampedClampedMode_length {L : ℝ} (hL : L ≠ 0) :
    clampedClampedMode L L = 0 := by
  simp [clampedClampedMode, mul_div_cancel_right₀ _ hL]

/-- Nonzero midspan displacement: for `L ≠ 0`, the clamped-clamped mode `1 - cos (2πx / L)`
takes the value `2` at `x = L / 2`. -/
lemma clampedClampedMode_midspan {L : ℝ} (hL : L ≠ 0) :
    clampedClampedMode L (L / 2) = 2 := by
  rw [clampedClampedMode, show 2 * Real.pi * (L / 2) / L = Real.pi by field_simp, Real.cos_pi]
  norm_num

/-- First derivative of the clamped-clamped mode. -/
lemma deriv_clampedClampedMode {L : ℝ} (hL : L ≠ 0) :
    deriv (clampedClampedMode L) =
      fun x => (2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L) := by
  have _ : L ≠ 0 := hL
  funext x
  have h := ((hasDerivAt_phase (2 * Real.pi) L x).cos.const_sub 1).deriv
  show deriv (fun x : ℝ => 1 - Real.cos (2 * Real.pi * x / L)) x = _
  rw [h]
  ring

/-- Second derivative of the clamped-clamped mode. -/
lemma iteratedDeriv_two_clampedClampedMode {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (clampedClampedMode L) x =
      (2 * Real.pi / L) ^ 2 * Real.cos (2 * Real.pi * x / L) := by
  unfold clampedClampedMode
  rw [iteratedDeriv_one_sub_cos two_pos hL,
    show iteratedDeriv 2 Real.cos = _ from Real.iteratedDeriv_even_cos 1]
  simp

/-- Fourth derivative of the clamped-clamped mode. -/
lemma iteratedDeriv_four_clampedClampedMode {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    iteratedDeriv 4 (clampedClampedMode L) x =
      -((2 * Real.pi / L) ^ 4) * Real.cos (2 * Real.pi * x / L) := by
  unfold clampedClampedMode
  rw [iteratedDeriv_one_sub_cos four_pos hL,
    show iteratedDeriv 4 Real.cos = _ from Real.iteratedDeriv_even_cos 2]
  simp

/-- Unrestricted algebraic form of the clamped-clamped column identity:
with axial load `P = 4π²EI / L²`, the mode `w = 1 - cos (2πx / L)`
satisfies the fourth-order Euler column equation
`EI * w'''' + P * w'' = 0` at every `x`, together with the clamped
displacement and slope conditions `w = w' = 0` at both supports, for
every real `EI` (the identity is linear in `EI`; the degenerate case
`EI = 0` makes both sides of the equation zero and carries no column
mechanics). This records one explicit eigenpair, not a lowest-mode or
completeness claim. -/
lemma clampedClamped_columnEquation {EI L : ℝ} (hL : 0 < L) :
    (∀ x : ℝ, EI * iteratedDeriv 4 (clampedClampedMode L) x +
        (4 * Real.pi ^ 2 * EI / L ^ 2) *
          iteratedDeriv 2 (clampedClampedMode L) x = 0) ∧
      clampedClampedMode L 0 = 0 ∧ clampedClampedMode L L = 0 ∧
        deriv (clampedClampedMode L) 0 = 0 ∧
          deriv (clampedClampedMode L) L = 0 := by
  have hLne : L ≠ 0 := hL.ne'
  refine ⟨fun x => ?_, clampedClampedMode_zero L, clampedClampedMode_length hLne, ?_, ?_⟩
  · rw [iteratedDeriv_four_clampedClampedMode hLne, iteratedDeriv_two_clampedClampedMode hLne]
    field_simp
    ring
  · simp [deriv_clampedClampedMode hLne]
  · simp [deriv_clampedClampedMode hLne, mul_div_cancel_right₀ _ hLne]

/-- The clamped-clamped Euler column eigenpair: for positive flexural
rigidity `EI` and column length `L`, `w = 1 - cos (2πx / L)` at axial
load `P = 4π²EI / L²` is a buckling eigenfunction of a fixed-fixed
column (both ends clamped). The factor `4` against the pinned-pinned
load `π²EI / L²` is the standard fixed-fixed Euler result (effective
length `L / 2`); see the module references. One explicit eigenpair, not
a lowest-mode or completeness claim. -/
theorem clampedClamped_eigenpair {EI L : ℝ} (hEI : 0 < EI) (hL : 0 < L) :
    (∀ x : ℝ, EI * iteratedDeriv 4 (clampedClampedMode L) x +
        (4 * Real.pi ^ 2 * EI / L ^ 2) *
          iteratedDeriv 2 (clampedClampedMode L) x = 0) ∧
      clampedClampedMode L 0 = 0 ∧ clampedClampedMode L L = 0 ∧
        deriv (clampedClampedMode L) 0 = 0 ∧
          deriv (clampedClampedMode L) L = 0 :=
  clampedClamped_columnEquation hL

/-! ## B. The clamped-free mode -/

/-- The clamped-free column mode `w(x) = 1 - cos (πx / (2L))` on a column
of length `L`, clamped at `x = 0` and free at `x = L`. This is one
explicit buckling eigenfunction; nothing here claims it is the lowest
mode or part of a complete set. -/
noncomputable def clampedFreeMode (L : ℝ) (x : ℝ) : ℝ :=
  1 - Real.cos (Real.pi * x / (2 * L))

/-- The clamped-free mode vanishes at the clamped support. -/
lemma clampedFreeMode_zero (L : ℝ) : clampedFreeMode L 0 = 0 := by
  simp [clampedFreeMode]

/-- Nonzero tip displacement: for `L ≠ 0`, the clamped-free mode `1 - cos (πx / (2L))` takes
the value `1` at the free end `x = L`. -/
lemma clampedFreeMode_tip {L : ℝ} (hL : L ≠ 0) :
    clampedFreeMode L L = 1 := by
  rw [clampedFreeMode, show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp,
    Real.cos_pi_div_two, sub_zero]

/-- First derivative of the clamped-free mode. -/
lemma deriv_clampedFreeMode {L : ℝ} (hL : L ≠ 0) :
    deriv (clampedFreeMode L) =
      fun x => (Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L)) := by
  have _ : L ≠ 0 := hL
  funext x
  have h := ((hasDerivAt_phase Real.pi (2 * L) x).cos.const_sub 1).deriv
  show deriv (fun x : ℝ => 1 - Real.cos (Real.pi * x / (2 * L))) x = _
  rw [h]
  ring

/-- Second derivative of the clamped-free mode. -/
lemma iteratedDeriv_two_clampedFreeMode {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (clampedFreeMode L) x =
      (Real.pi / (2 * L)) ^ 2 * Real.cos (Real.pi * x / (2 * L)) := by
  unfold clampedFreeMode
  rw [iteratedDeriv_one_sub_cos two_pos (mul_ne_zero two_ne_zero hL),
    show iteratedDeriv 2 Real.cos = _ from Real.iteratedDeriv_even_cos 1]
  simp

/-- Third derivative of the clamped-free mode. -/
lemma iteratedDeriv_three_clampedFreeMode {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    iteratedDeriv 3 (clampedFreeMode L) x =
      -((Real.pi / (2 * L)) ^ 3) * Real.sin (Real.pi * x / (2 * L)) := by
  unfold clampedFreeMode
  rw [iteratedDeriv_one_sub_cos three_pos (mul_ne_zero two_ne_zero hL),
    show iteratedDeriv 3 Real.cos = _ from Real.iteratedDeriv_odd_cos 1]
  simp

/-- Fourth derivative of the clamped-free mode. -/
lemma iteratedDeriv_four_clampedFreeMode {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    iteratedDeriv 4 (clampedFreeMode L) x =
      -((Real.pi / (2 * L)) ^ 4) * Real.cos (Real.pi * x / (2 * L)) := by
  unfold clampedFreeMode
  rw [iteratedDeriv_one_sub_cos four_pos (mul_ne_zero two_ne_zero hL),
    show iteratedDeriv 4 Real.cos = _ from Real.iteratedDeriv_even_cos 2]
  simp

/-- Unrestricted algebraic form of the clamped-free column identity,
for every real `EI` (linear in `EI`; the degenerate `EI = 0` case
carries no column mechanics): with axial load `P = π²EI / (4L²)`, the
mode `w = 1 - cos (πx / (2L))` satisfies the fourth-order Euler column
equation `EI * w'''' + P * w'' = 0` at every `x`, the clamped conditions
`w(0) = w'(0) = 0`, and the load-dependent free-end natural conditions
`w''(L) = 0` and `EI * w'''(L) + P * w'(L) = 0`. -/
lemma clampedFree_columnEquation {EI L : ℝ} (hL : 0 < L) :
    (∀ x : ℝ, EI * iteratedDeriv 4 (clampedFreeMode L) x +
        (Real.pi ^ 2 * EI / (4 * L ^ 2)) *
          iteratedDeriv 2 (clampedFreeMode L) x = 0) ∧
      clampedFreeMode L 0 = 0 ∧ deriv (clampedFreeMode L) 0 = 0 ∧
        iteratedDeriv 2 (clampedFreeMode L) L = 0 ∧
          EI * iteratedDeriv 3 (clampedFreeMode L) L +
            (Real.pi ^ 2 * EI / (4 * L ^ 2)) *
              deriv (clampedFreeMode L) L = 0 := by
  have hLne : L ≠ 0 := hL.ne'
  have hphaseL : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp
  refine ⟨fun x => ?_, clampedFreeMode_zero L, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_four_clampedFreeMode hLne x, iteratedDeriv_two_clampedFreeMode hLne x]
    field_simp
    ring
  · simp [deriv_clampedFreeMode hLne]
  · rw [iteratedDeriv_two_clampedFreeMode hLne L, hphaseL, Real.cos_pi_div_two, mul_zero]
  · simp only [iteratedDeriv_three_clampedFreeMode hLne L, deriv_clampedFreeMode hLne, hphaseL,
      Real.sin_pi_div_two]
    field_simp
    ring

/-- The clamped-free Euler column eigenpair: for positive flexural
rigidity `EI` and column length `L`, `w = 1 - cos (πx / (2L))` at axial
load `P = π²EI / (4L²)` is a buckling eigenfunction of a clamped-free
column. One explicit eigenpair, not a first-eigenvalue or completeness
claim. -/
theorem clampedFree_eigenpair {EI L : ℝ} (hEI : 0 < EI) (hL : 0 < L) :
    (∀ x : ℝ, EI * iteratedDeriv 4 (clampedFreeMode L) x +
        (Real.pi ^ 2 * EI / (4 * L ^ 2)) *
          iteratedDeriv 2 (clampedFreeMode L) x = 0) ∧
      clampedFreeMode L 0 = 0 ∧ deriv (clampedFreeMode L) 0 = 0 ∧
        iteratedDeriv 2 (clampedFreeMode L) L = 0 ∧
          EI * iteratedDeriv 3 (clampedFreeMode L) L +
            (Real.pi ^ 2 * EI / (4 * L ^ 2)) *
              deriv (clampedFreeMode L) L = 0 :=
  clampedFree_columnEquation hL

/-! ## C. The pinned-pinned energy threshold -/

/-- For `L > 0`, substituting `y = πx / L` turns an integral over `[0, L]` into
`L / π` times an integral over `[0, π]`. -/
private theorem aux_integral_comp_pi_div {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..L, f (Real.pi * x / L))
      = L / Real.pi * ∫ y in (0 : ℝ)..Real.pi, f y := by
  have hk0 : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have hphase : ∀ x : ℝ, Real.pi * x / L = Real.pi / L * x := fun x => by ring
  have hkL : Real.pi / L * L = Real.pi := by field_simp
  simp_rw [hphase]
  rw [intervalIntegral.integral_comp_mul_left f hk0, mul_zero, hkL, inv_div, smul_eq_mul]

private theorem aux_sin_sq {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (Real.sin (Real.pi * x / L)) ^ 2) = L / 2 := by
  rw [aux_integral_comp_pi_div hL (fun y => Real.sin y ^ 2), integral_sin_sq]
  simp
  field_simp

private theorem aux_cos_sq {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (Real.cos (Real.pi * x / L)) ^ 2) = L / 2 := by
  rw [aux_integral_comp_pi_div hL (fun y => Real.cos y ^ 2), integral_cos_sq]
  simp
  field_simp

/-- Integration by parts for a `C^2` deflection vanishing at both
ends: `∫ (w')^2 = -∫ w * w''` on `[0, L]`. -/
theorem integral_deriv_sq_eq_neg {L : ℝ} (hL : 0 < L) {w w' w'' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 L, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Set.Icc 0 L, HasDerivAt w' (w'' x) x)
    (hw'' : ContinuousOn w'' (Set.Icc 0 L))
    (h0 : w 0 = 0) (hL0 : w L = 0) :
    (∫ x in (0 : ℝ)..L, (w' x) ^ 2) =
      -∫ x in (0 : ℝ)..L, w x * w'' x := by
  rw [← Set.uIcc_of_le hL.le] at hw hw' hw''
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hw'
    (HasDerivAt.continuousOn hw').intervalIntegrable hw''.intervalIntegrable
  rw [h, h0, hL0]
  simp [pow_two]

/-- The pinned-column energy threshold: for `L > 0` and a `C^2`
deflection vanishing at both ends,
`∫ (w')^2 ≤ (L / π)^2 * ∫ (w'')^2`. -/
theorem integral_deriv_sq_le {L : ℝ} (hL : 0 < L)
    {w w' w'' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 L, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Set.Icc 0 L, HasDerivAt w' (w'' x) x)
    (hw'' : ContinuousOn w'' (Set.Icc 0 L))
    (h0 : w 0 = 0) (hL0 : w L = 0) :
    (∫ x in (0 : ℝ)..L, (w' x) ^ 2) ≤
      (L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, (w'' x) ^ 2 := by
  have hw_cont : ContinuousOn w (Set.Icc 0 L) := HasDerivAt.continuousOn hw
  have hIBP := integral_deriv_sq_eq_neg hL hw hw' hw'' h0 hL0
  have hW : ∫ x in (0 : ℝ)..L, (w x) ^ 2 ≤ (L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, (w' x) ^ 2 := by
    simpa using MetaMathlibExt.wirtinger_inequality_Icc hL w w'
      (fun x hx => (hw x hx).hasDerivWithinAt) (HasDerivAt.continuousOn hw') h0 hL0
  have ht : 0 < (L / Real.pi) ^ 2 := by positivity
  set t := (L / Real.pi) ^ 2
  have hB : IntervalIntegrable (fun x => w x ^ 2) MeasureTheory.volume 0 L :=
    (hw_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hC : IntervalIntegrable (fun x => t ^ 2 * w'' x ^ 2) MeasureTheory.volume 0 L :=
    ((hw''.pow 2).intervalIntegrable_of_Icc hL.le).const_mul (t ^ 2)
  have hD : IntervalIntegrable (fun x => 2 * t * (w x * w'' x)) MeasureTheory.volume 0 L :=
    ((hw_cont.mul hw'').intervalIntegrable_of_Icc hL.le).const_mul (2 * t)
  -- with `t = (L / π) ^ 2`, integrate `0 ≤ (w + t * w'') ^ 2` over `[0, L]`
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (w x ^ 2 + (2 * t * (w x * w'' x) + t ^ 2 * w'' x ^ 2)) :=
    intervalIntegral.integral_nonneg hL.le fun x _ =>
      (sq_nonneg (w x + t * w'' x)).trans_eq (by ring)
  rw [intervalIntegral.integral_add hB (hD.add hC), intervalIntegral.integral_add hD hC,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  refine le_of_mul_le_mul_left ?_ ht
  linear_combination hnn + hW + 2 * t * hIBP

/-- Lower bound for the pinned-column quadratic energy
`Q = EI * ∫ (w'')^2 - P * ∫ (w')^2`: it is at least
`(π^2 * EI / L^2 - P) * ∫ (w')^2`. -/
theorem quadratic_energy_lower {EI L P : ℝ} (hEI : 0 < EI)
    (hL : 0 < L) {w w' w'' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 L, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Set.Icc 0 L, HasDerivAt w' (w'' x) x)
    (hw'' : ContinuousOn w'' (Set.Icc 0 L))
    (h0 : w 0 = 0) (hL0 : w L = 0) :
    (Real.pi ^ 2 * EI / L ^ 2 - P) *
        ∫ x in (0 : ℝ)..L, (w' x) ^ 2 ≤
      EI * (∫ x in (0 : ℝ)..L, (w'' x) ^ 2) -
        P * ∫ x in (0 : ℝ)..L, (w' x) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (integral_deriv_sq_le hL hw hw' hw'' h0 hL0)
    (by positivity : 0 ≤ Real.pi ^ 2 * EI / L ^ 2)
  rw [← mul_assoc, show Real.pi ^ 2 * EI / L ^ 2 * (L / Real.pi) ^ 2 = EI by field_simp] at h
  linarith

/-- If the deflection is nonzero somewhere on `[0, L]`, the slope
energy `∫ (w')^2` is strictly positive. -/
theorem integral_deriv_sq_pos {L : ℝ} (hL : 0 < L)
    {w w' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 L, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 0 L))
    (h0 : w 0 = 0)
    (hne : ∃ x : ℝ, x ∈ Set.Icc 0 L ∧ w x ≠ 0) :
    0 < ∫ x in (0 : ℝ)..L, (w' x) ^ 2 := by
  refine intervalIntegral.integral_pos hL (hw'.pow 2) (fun x _ => sq_nonneg _) ?_
  by_contra! hcon
  obtain ⟨x, hx, hxne⟩ := hne
  refine hxne ((constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hw)
    (fun y hy => ?_) x hx).trans h0)
  have hy' := Set.Ico_subset_Icc_self hy
  rw [← sq_eq_zero_iff.1 ((hcon y hy').antisymm (sq_nonneg _))]
  exact (hw y hy').hasDerivWithinAt

/-- Below the critical load `π^2 * EI / L^2`, the quadratic energy
of a deflection that is nonzero somewhere on `[0, L]` is strictly
positive. -/
theorem quadratic_energy_pos_of_lt {EI L P : ℝ} (hEI : 0 < EI)
    (hL : 0 < L) (hP : P < Real.pi ^ 2 * EI / L ^ 2)
    {w w' w'' : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 L, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Set.Icc 0 L, HasDerivAt w' (w'' x) x)
    (hw'' : ContinuousOn w'' (Set.Icc 0 L))
    (h0 : w 0 = 0) (hL0 : w L = 0)
    (hne : ∃ x : ℝ, x ∈ Set.Icc 0 L ∧ w x ≠ 0) :
    0 < EI * (∫ x in (0 : ℝ)..L, (w'' x) ^ 2) -
        P * ∫ x in (0 : ℝ)..L, (w' x) ^ 2 := by
  exact (mul_pos (sub_pos.2 hP)
    (integral_deriv_sq_pos hL hw (HasDerivAt.continuousOn hw') h0 hne)).trans_le
      (quadratic_energy_lower hEI hL hw hw' hw'' h0 hL0)


/-- The first pinned mode `x ↦ sin (π * x / L)`. -/
noncomputable def pinnedMode (L x : ℝ) : ℝ := Real.sin (Real.pi * x / L)

/-- The pinned mode vanishes at the left support. -/
lemma pinnedMode_zero (L : ℝ) : pinnedMode L 0 = 0 := by
  simp [pinnedMode]

/-- The pinned mode vanishes at the right support. -/
lemma pinnedMode_length (L : ℝ) : pinnedMode L L = 0 := by
  by_cases hL : L = 0
  · simp [pinnedMode, hL]
  · have hph : Real.pi * L / L = Real.pi := by field_simp
    simp [pinnedMode, hph]

/-- First derivative of the pinned mode at a point. -/
lemma hasDerivAt_pinnedMode (L x : ℝ) :
    HasDerivAt (pinnedMode L)
      ((Real.pi / L) * Real.cos (Real.pi * x / L)) x := by
  rw [mul_comm]
  exact (hasDerivAt_phase Real.pi L x).sin

/-- First derivative of the pinned mode. -/
lemma deriv_pinnedMode (L : ℝ) :
    deriv (pinnedMode L) =
      fun x => (Real.pi / L) * Real.cos (Real.pi * x / L) :=
  funext fun x => (hasDerivAt_pinnedMode L x).deriv

/-- Second derivative of the pinned mode. -/
lemma iteratedDeriv_two_pinnedMode (L x : ℝ) :
    iteratedDeriv 2 (pinnedMode L) x =
      -(Real.pi / L) ^ 2 * Real.sin (Real.pi * x / L) := by
  unfold pinnedMode
  simp_rw [mul_div_right_comm Real.pi _ L]
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin, Real.iteratedDeriv_even_sin 1]
  simp

/-- Integral of the squared pinned mode over `[0, L]` is `L / 2`. -/
theorem integral_pinnedMode_sq {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (pinnedMode L x) ^ 2) = L / 2 := by
  simp only [pinnedMode]
  exact aux_sin_sq hL

/-- Integral of the squared derivative of the pinned mode over
`[0, L]` is `(π / L)^2 * (L / 2)`. -/
theorem integral_pinnedMode_slope_sq {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (deriv (pinnedMode L) x) ^ 2) =
      (Real.pi / L) ^ 2 * (L / 2) := by
  simp only [deriv_pinnedMode, mul_pow, intervalIntegral.integral_const_mul, aux_cos_sq hL]

/-- Integral of the squared second derivative of the pinned mode
over `[0, L]` is `(π / L)^4 * (L / 2)`. -/
theorem integral_pinnedMode_curvature_sq {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (iteratedDeriv 2 (pinnedMode L) x) ^ 2) =
      (Real.pi / L) ^ 4 * (L / 2) := by
  simp only [iteratedDeriv_two_pinnedMode, mul_pow, intervalIntegral.integral_const_mul,
    aux_sin_sq hL]
  ring

/-- At the critical load `P = π^2 * EI / L^2`, the quadratic energy
of the pinned sine mode is exactly zero. -/
theorem pinnedMode_energy_eq_zero {EI L : ℝ}
    (hL : 0 < L) :
    EI * (∫ x in (0 : ℝ)..L, (iteratedDeriv 2 (pinnedMode L) x) ^ 2) -
      (Real.pi ^ 2 * EI / L ^ 2) * (∫ x in (0 : ℝ)..L,
        (deriv (pinnedMode L) x) ^ 2) = 0 := by
  rw [integral_pinnedMode_curvature_sq hL, integral_pinnedMode_slope_sq hL]
  field_simp
  ring

/-- Above the critical load, the quadratic energy of the pinned
sine mode is strictly negative. -/
theorem pinnedMode_energy_neg {EI L P : ℝ}
    (hL : 0 < L) (hP : Real.pi ^ 2 * EI / L ^ 2 < P) :
    EI * (∫ x in (0 : ℝ)..L, (iteratedDeriv 2 (pinnedMode L) x) ^ 2) -
      P * (∫ x in (0 : ℝ)..L, (deriv (pinnedMode L) x) ^ 2) < 0 := by
  have hpos : 0 < ∫ x in (0 : ℝ)..L, (deriv (pinnedMode L) x) ^ 2 := by
    rw [integral_pinnedMode_slope_sq hL]
    positivity
  linarith [pinnedMode_energy_eq_zero (EI := EI) hL, mul_lt_mul_of_pos_right hP hpos]

end Elasticity
