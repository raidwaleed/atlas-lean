/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration from two-point arc energy on a circle
-/

open Set MeasureTheory

namespace MathlibExt

/-- Let `ν` be a finite measure of positive mass `M` on the circle of length `L > 0`.
Write `I` for the integral of `d * (L - d)` against `ν` in both variables, where `d` is
the shorter arc distance. For every `0 < ε ≤ L/4`, some center has mass at most
`2 * I / (M * ε * L)` outside its open ball of radius `ε`. -/
public theorem circle_distance_mass_concentration (L : ℝ) [Fact (0 < L)]
    (ν : Measure (AddCircle L)) [IsFiniteMeasure ν] (ε : ℝ) :
    let M := ν.real univ
    let I := ∫ x, ∫ y, dist x y * (L - dist x y) ∂ν ∂ν
    0 < M → 0 < ε → ε ≤ L / 4 → ∃ a : AddCircle L,
      ν.real {x | ε ≤ dist a x} ≤ 2 * I / (M * ε * L) := by
  intro M I hM hε _
  have hL : 0 < L := Fact.out
  have hν : ν ≠ 0 := by
    intro h
    simp [M, h] at hM
  let K (x y : AddCircle L) := dist x y * (L - dist x y)
  have hc : Continuous (Function.uncurry K) :=
    (continuous_fst.dist continuous_snd).mul
      (continuous_const.sub (continuous_fst.dist continuous_snd))
  have hi : Integrable (Function.uncurry K) (ν.prod ν) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨a, ha⟩ := exists_le_average hν hi.integral_prod_left
  rw [average_eq, smul_eq_mul] at ha
  have havg : M * (∫ x, K a x ∂ν) ≤ I := (le_inv_mul_iff₀ hM).mp ha
  have hslice : Integrable (K a) ν :=
    (hc.comp (Continuous.prodMk_right a)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have cap (x : AddCircle L) : L / 2 ≤ L - dist a x := by
    have h := AddCircle.norm_le_half_period L (x := a - x) hL.ne'
    rw [abs_of_pos hL, ← dist_eq_norm] at h
    linarith
  have nonneg : 0 ≤ᵐ[ν] K a := ae_of_all _ fun x =>
    mul_nonneg dist_nonneg ((half_pos hL).le.trans (cap x))
  have far : {x | ε ≤ dist a x} ⊆ {x | ε * (L / 2) ≤ K a x} :=
    fun x hx => mul_le_mul hx (cap x) (half_pos hL).le dist_nonneg
  have bound : ε * (L / 2) * ν.real {x | ε ≤ dist a x} ≤ ∫ x, K a x ∂ν :=
    (mul_le_mul_of_nonneg_left (measureReal_mono far) (mul_pos hε (half_pos hL)).le).trans
      (mul_meas_ge_le_integral_of_nonneg nonneg hslice _)
  refine ⟨a, (le_div_iff₀ (mul_pos (mul_pos hM hε) hL)).mpr ?_⟩
  calc
    _ = 2 * (M * (ε * (L / 2) * ν.real {x | ε ≤ dist a x})) := by ring
    _ ≤ 2 * I := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left bound hM.le).trans havg) (by norm_num)

end MathlibExt
