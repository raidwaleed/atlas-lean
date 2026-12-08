/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The tangent-point method for a rotation curve -/

open Set

namespace WantedExt.Physics

open Real

/-- Let a flat disk rotate about its centre with angular speed `Ω R` at radius `R`, where
`Ω : ℝ → ℝ` is strictly decreasing on `(0, ∞)`, and let all matter move on circular orbits in the
disk plane. An observer at radius `R₀ > 0` moves with the local circular velocity
`V₀ = Ω R₀ * R₀`. A sight line in the plane at longitude `l ∈ (0, π / 2)`, measured from the
direction to the centre, reaches the point at distance `s ≥ 0`, at radius
`Rad s = √(R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l)`, and the line-of-sight velocity of that point
relative to the observer is `v s = (Ω (Rad s) - Ω R₀) * R₀ * sin l`. Then:

1. `Rad s ≥ R₀ * sin l` for all `s ≥ 0`, with equality only at the tangent point
   `s = R₀ * cos l`;
2. `v` attains its maximum over `s ≥ 0` only at that tangent point, and the maximum is the
   terminal velocity `vt = (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l`, which is positive;
3. the circular speed `Ω R * R` at the tangent radius `R = R₀ * sin l` is `vt + V₀ * sin l`.

The fourth quadrant `l ∈ (-π / 2, 0)` is the mirror case and is not stated.

Source: N. M. McClure-Griffiths and J. M. Dickey, *Milky Way kinematics: measurements at the
subcentral point of the fourth quadrant*, arXiv:0708.0870v1 (2007), Eq. (1) and Section 4.3. -/
public theorem tangentPoint_rotationCurve {R₀ l : ℝ} (hR₀ : 0 < R₀) (hl : l ∈ Ioo 0 (π / 2))
    (Ω : ℝ → ℝ) (hΩ : StrictAntiOn Ω (Ioi 0)) :
    let Rad : ℝ → ℝ := fun s => √(R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l)
    let v : ℝ → ℝ := fun s => (Ω (Rad s) - Ω R₀) * R₀ * sin l
    let vt : ℝ := (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l
    (∀ s : ℝ, 0 ≤ s → R₀ * sin l ≤ Rad s ∧ (Rad s = R₀ * sin l ↔ s = R₀ * cos l)) ∧
    (∀ s : ℝ, 0 ≤ s → v s ≤ vt ∧ (v s = vt ↔ s = R₀ * cos l)) ∧ 0 < vt ∧
    Ω (R₀ * sin l) * (R₀ * sin l) = vt + Ω R₀ * R₀ * sin l := by
  intro Rad v vt
  have hsin_pos : 0 < sin l :=
    sin_pos_of_pos_of_lt_pi hl.1 (hl.2.trans (half_lt_self pi_pos))
  have hcos_pos : 0 < cos l :=
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos pi_pos)).trans hl.1, hl.2⟩
  have hsin_lt_one : sin l < 1 := by
    have hsq : sin l ^ 2 + cos l ^ 2 = 1 := sin_sq_add_cos_sq l
    nlinarith [sq_pos_of_pos hcos_pos]
  have hRsin_pos : 0 < R₀ * sin l := mul_pos hR₀ hsin_pos
  have hRsin_lt : R₀ * sin l < R₀ := by nlinarith
  have hsq_id : ∀ s : ℝ,
      R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l = (R₀ * sin l) ^ 2 + (s - R₀ * cos l) ^ 2 := by
    intro s
    have h1 := sin_sq_add_cos_sq l
    nlinarith
  have hRad : ∀ s : ℝ, 0 ≤ s →
      R₀ * sin l ≤ Rad s ∧ (Rad s = R₀ * sin l ↔ s = R₀ * cos l) := by
    intro s _
    have hge : (R₀ * sin l) ^ 2 ≤ R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l := by
      rw [hsq_id s]
      linarith [sq_nonneg (s - R₀ * cos l)]
    have hle : R₀ * sin l ≤ Rad s := by
      rw [← sqrt_sq hRsin_pos.le]
      exact sqrt_le_sqrt hge
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hsq : R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l = (R₀ * sin l) ^ 2 := by
        have hnonneg : 0 ≤ R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l :=
          (sq_nonneg _).trans hge
        have h1 := congrArg (fun x => x ^ 2) heq
        simpa only [Rad, sq_sqrt hnonneg] using h1
      rw [hsq_id s] at hsq
      have hz : (s - R₀ * cos l) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro hs
      dsimp only [Rad]
      rw [hsq_id s, hs, sub_self, zero_pow two_ne_zero, add_zero, sqrt_sq hRsin_pos.le]
  have hv : ∀ s : ℝ, 0 ≤ s → v s ≤ vt ∧ (v s = vt ↔ s = R₀ * cos l) := by
    intro s hs
    obtain ⟨hle, hiff⟩ := hRad s hs
    have hRad_pos : 0 < Rad s := hRsin_pos.trans_le hle
    have hΩ_le : Ω (Rad s) ≤ Ω (R₀ * sin l) := hΩ.antitoneOn hRsin_pos hRad_pos hle
    refine ⟨?_, ?_⟩
    · dsimp only [v, vt]
      have h1 : (Ω (Rad s) - Ω R₀) * (R₀ * sin l) ≤ (Ω (R₀ * sin l) - Ω R₀) * (R₀ * sin l) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hΩ_le (Ω R₀)) hRsin_pos.le
      linarith
    · constructor
      · intro heq
        dsimp only [v, vt] at heq
        have h1 : (Ω (Rad s) - Ω R₀) * (R₀ * sin l) = (Ω (R₀ * sin l) - Ω R₀) * (R₀ * sin l) := by
          linarith
        have hΩ_eq : Ω (Rad s) = Ω (R₀ * sin l) := by
          have h2 := mul_right_cancel₀ hRsin_pos.ne' h1
          linarith
        exact hiff.mp (hΩ.injOn hRad_pos hRsin_pos hΩ_eq)
      · intro hs_eq
        dsimp only [v, vt]
        rw [hiff.mpr hs_eq]
  have hvt_pos : 0 < vt := by
    dsimp only [vt]
    have hlt : Ω R₀ < Ω (R₀ * sin l) := hΩ hRsin_pos hR₀ hRsin_lt
    have h1 : 0 < (Ω (R₀ * sin l) - Ω R₀) * (R₀ * sin l) :=
      mul_pos (sub_pos.mpr hlt) hRsin_pos
    linarith
  have hspeed : Ω (R₀ * sin l) * (R₀ * sin l) = vt + Ω R₀ * R₀ * sin l := by
    dsimp only [vt]
    ring
  exact ⟨hRad, hv, hvt_pos, hspeed⟩

end WantedExt.Physics
