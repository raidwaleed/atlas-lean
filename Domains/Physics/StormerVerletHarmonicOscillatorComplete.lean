/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Function.Iterate
public import PhyslibExt.Mechanics.HarmonicMechanics
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Matrix

namespace WantedExt.Physics

/-- For frequency `ω > 0` and step size `h > 0`, velocity Störmer–Verlet for
`q'' = -ω² q` has matrix `[[a, h], [-h * c, a]]`, where
`a = 1 - h²ω²/2` and `c = ω²(1 - h²ω²/4)`, and determinant one. It preserves
`I(q, v) = v² + c q²` for every positive step size. All forward orbits are bounded
if and only if `hω < 2`. At `hω = 2` some orbit grows linearly, and at `hω > 2`
some orbit grows exponentially: growth means positive upper and lower bounds
on the state norm by multiples of `n + 1` or `ρ ^ n`, respectively, with `ρ > 1`.
In the stable regime `κ = 1 - h²ω²/4 ∈ (0, 1)`, and the unit-mass oscillator
energy at every iterate lies between `κ` and `κ⁻¹` times its initial value.

Source: E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration
illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003), 399–450,
https://doi.org/10.1017/S0962492902000144. -/
public theorem stormer_verlet_harmonic_oscillator (ω h : ℝ)
    (hω : 0 < ω) (hh : 0 < h) :
    let step : ℝ × ℝ → ℝ × ℝ := fun z =>
      let vHalf := z.2 - (h / 2) * ω ^ 2 * z.1
      let qNext := z.1 + h * vHalf
      (qNext, vHalf - (h / 2) * ω ^ 2 * qNext)
    let orbit : ℝ × ℝ → ℕ → ℝ × ℝ := fun z n => step^[n] z
    let κ : ℝ := 1 - h ^ 2 * ω ^ 2 / 4
    let a : ℝ := 1 - h ^ 2 * ω ^ 2 / 2
    let c : ℝ := ω ^ 2 * κ
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, h; -h * c, a]
    let I : ℝ × ℝ → ℝ := fun z => z.2 ^ 2 + c * z.1 ^ 2
    let E : ℝ × ℝ → ℝ := fun z =>
      PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy 1 (ω ^ 2) z.1 z.2
    ((∀ z : ℝ × ℝ, ![(step z).1, (step z).2] = M *ᵥ ![z.1, z.2]) ∧
      M.det = 1) ∧
    (∀ z : ℝ × ℝ, I (step z) = I z) ∧
    ((∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range (orbit z))) ↔ h * ω < 2) ∧
    (h * ω = 2 → ∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖orbit z n‖ ∧
        ‖orbit z n‖ ≤ B * ((n : ℝ) + 1)) ∧
    (2 < h * ω → ∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ρ ^ n) ∧
    (h * ω < 2 → 0 < κ ∧ κ < 1 ∧ ∀ (z : ℝ × ℝ) (n : ℕ),
      κ * E z ≤ E (orbit z n) ∧ E (orbit z n) ≤ κ⁻¹ * E z) := by
  intro step orbit κ a c M I E
  have hstep_eq : ∀ z : ℝ × ℝ, step z = (a * z.1 + h * z.2, -h * c * z.1 + a * z.2) := by
    intro z
    apply Prod.ext <;> simp only [step, a, c, κ] <;> ring
  have hmat : ∀ z : ℝ × ℝ, ![(step z).1, (step z).2] = M *ᵥ ![z.1, z.2] := by
    intro z
    ext i
    fin_cases i <;>
      simp [hstep_eq, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : M.det = 1 := by
    simp only [M, Matrix.det_fin_two_of, a, c, κ]
    ring
  have hI_step : ∀ z : ℝ × ℝ, I (step z) = I z := by
    intro z
    simp only [I, hstep_eq, a, c, κ]
    ring
  have hI_orbit : ∀ (z : ℝ × ℝ) (n : ℕ), I (orbit z n) = I z := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [orbit, Function.iterate_succ_apply']
      rw [hI_step]
      exact ih
  have hcrit : h * ω = 2 → ∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖orbit z n‖ ∧
        ‖orbit z n‖ ≤ B * ((n : ℝ) + 1) := by
    intro h2
    have hsq : h ^ 2 * ω ^ 2 = 4 := by nlinarith
    have ha : a = -1 := by simp only [a, hsq]; norm_num
    have hc : c = 0 := by simp only [c, κ, hsq]; norm_num
    have horb : ∀ n : ℕ, orbit (0, 1) n = ((-1 : ℝ) ^ (n + 1) * (n : ℝ) * h, (-1 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp [orbit]
      | succ n ih =>
        simp only [orbit, Function.iterate_succ_apply']
        rw [show step^[n] (0, 1) = ((-1 : ℝ) ^ (n + 1) * (n : ℝ) * h, (-1 : ℝ) ^ n) from ih,
          hstep_eq, ha, hc]
        apply Prod.ext <;> push_cast <;> ring
    refine ⟨(0, 1), min (h / 2) (1 / 2), h + 1, by positivity, by positivity, fun n => ?_⟩
    rw [horb n, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hq : |(-1 : ℝ) ^ (n + 1) * (n : ℝ) * h| = (n : ℝ) * h := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hh]
    have hv : |(-1 : ℝ) ^ n| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hq, hv]
    constructor
    · rcases eq_or_ne n 0 with rfl | hn
      · simp only [Nat.cast_zero, zero_mul, zero_add, mul_one, le_max_iff]
        right
        exact (min_le_right _ _).trans (by norm_num)
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hmin : min (h / 2) (1 / 2) ≤ h / 2 := min_le_left _ _
        have hle : min (h / 2) (1 / 2) * ((n : ℝ) + 1) ≤ (n : ℝ) * h := by nlinarith
        exact le_max_of_le_left hle
    · apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hunstab : 2 < h * ω → ∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ρ ^ n := by
    intro hgt
    have hsq : 4 < h ^ 2 * ω ^ 2 := by nlinarith
    have ha_lt : a < -1 := by simp only [a]; linarith
    have hd_pos : 0 < a ^ 2 - 1 := by nlinarith
    set s : ℝ := Real.sqrt (a ^ 2 - 1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
    have hs_sq : s ^ 2 = a ^ 2 - 1 := Real.sq_sqrt hd_pos.le
    have hhc : -h ^ 2 * c = a ^ 2 - 1 := by simp only [a, c, κ]; ring
    set lam : ℝ := a - s
    set ρ : ℝ := -lam
    have hρ_gt : 1 < ρ := by simp only [ρ, lam]; linarith
    have horb : ∀ n : ℕ, orbit (h, -s) n = (lam ^ n * h, lam ^ n * (-s)) := by
      intro n
      induction n with
      | zero => simp [orbit]
      | succ n ih =>
        simp only [orbit, Function.iterate_succ_apply']
        rw [show step^[n] (h, -s) = (lam ^ n * h, lam ^ n * (-s)) from ih, hstep_eq]
        apply Prod.ext
        · simp only [lam]; ring
        · have hkey : -h * c * h + a * (-s) = (a - s) * (-s) := by nlinarith
          have hgoal : -h * c * (lam ^ n * h) + a * (lam ^ n * (-s)) =
              lam ^ n * (-h * c * h + a * (-s)) := by ring
          rw [hgoal, hkey]
          simp only [lam]; ring
    refine ⟨(h, -s), ρ, max h s, max h s, hρ_gt, lt_max_of_lt_left hh, lt_max_of_lt_left hh,
      fun n => ?_⟩
    rw [horb n, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlam_abs : |lam| = ρ := abs_of_neg (by simp only [ρ, lam] at hρ_gt ⊢; linarith)
    have h1 : |lam ^ n * h| = ρ ^ n * h := by
      rw [abs_mul, abs_pow, hlam_abs, abs_of_pos hh]
    have h2 : |lam ^ n * (-s)| = ρ ^ n * s := by
      rw [abs_mul, abs_pow, hlam_abs, abs_neg, abs_of_pos hs_pos]
    rw [h1, h2, ← mul_max_of_nonneg _ _ (pow_nonneg (by linarith) n), mul_comm]
    exact ⟨le_rfl, le_rfl⟩
  have hstab_iff : (∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range (orbit z))) ↔ h * ω < 2 := by
    constructor
    · intro hbdd
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h2 | hgt
      · obtain ⟨z, A, B, hA, -, hgrow⟩ := hcrit h2.symm
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp (hbdd z)
        obtain ⟨n, hn⟩ := exists_nat_gt (R / A)
        have hmem : orbit z n ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hlow := (hgrow n).1
        have hRA : R < A * (n : ℝ) := (div_lt_iff₀' hA).mp hn
        linarith
      · obtain ⟨z, ρ, A, B, hρ, hA, -, hgrow⟩ := hunstab hgt
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp (hbdd z)
        have hρ1 : 0 < ρ - 1 := by linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (R / (A * (ρ - 1)))
        have hmem : orbit z n ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hlow := (hgrow n).1
        have hbern : 1 + (n : ℝ) * (ρ - 1) ≤ ρ ^ n := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ ρ - 1 by linarith) n
          simpa [add_sub_cancel] using this
        have hRA : R < A * (ρ - 1) * (n : ℝ) := (div_lt_iff₀' (by positivity)).mp hn
        nlinarith
    · intro hlt z
      have hκ_pos : 0 < κ := by
        have hhw : 0 < h * ω := mul_pos hh hω
        have hsq : h ^ 2 * ω ^ 2 = (h * ω) ^ 2 := by ring
        simp only [κ, hsq]
        nlinarith
      have hc_pos : 0 < c := by positivity
      have hI_nonneg : 0 ≤ I z := by
        simp only [I]
        positivity
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨max (Real.sqrt (I z / c)) (Real.sqrt (I z)), ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hIn : (orbit z n).2 ^ 2 + c * (orbit z n).1 ^ 2 = I z := hI_orbit z n
      have hv_le : |(orbit z n).2| ≤ Real.sqrt (I z) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (orbit z n).1])
      have hq_le : |(orbit z n).1| ≤ Real.sqrt (I z / c) := by
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        rw [le_div_iff₀ hc_pos]
        nlinarith [sq_nonneg (orbit z n).2]
      exact max_le (le_max_of_le_left hq_le) (le_max_of_le_right hv_le)
  have henergy : h * ω < 2 → 0 < κ ∧ κ < 1 ∧ ∀ (z : ℝ × ℝ) (n : ℕ),
      κ * E z ≤ E (orbit z n) ∧ E (orbit z n) ≤ κ⁻¹ * E z := by
    intro hlt
    have hκ_pos : 0 < κ := by
      have hhw : 0 < h * ω := mul_pos hh hω
      have hsq : h ^ 2 * ω ^ 2 = (h * ω) ^ 2 := by ring
      simp only [κ, hsq]
      nlinarith
    have hκ_lt : κ < 1 := by
      have hpos : 0 < h ^ 2 * ω ^ 2 := by positivity
      simp only [κ]
      linarith
    refine ⟨hκ_pos, hκ_lt, fun z n => ?_⟩
    have hEI : ∀ w : ℝ × ℝ, κ * (2 * E w) ≤ I w ∧ I w ≤ 2 * E w := by
      intro w
      simp only [E, I, c, PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy]
      have hq : 0 ≤ ω ^ 2 * w.1 ^ 2 := by positivity
      constructor <;> nlinarith [sq_nonneg w.2]
    have hIn : I (orbit z n) = I z := hI_orbit z n
    have hz := hEI z
    have hn := hEI (orbit z n)
    constructor
    · linarith
    · rw [le_inv_mul_iff₀ hκ_pos]
      linarith
  exact ⟨⟨hmat, hdet⟩, hI_step, hstab_iff, hcrit, hunstab, henergy⟩

end WantedExt.Physics
