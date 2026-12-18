/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.UnderdampedStepResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step response and overshoot of an underdamped second-order system

Proves `ControlTheory.UnderdampedStep.solution_and_overshoot`: existence, uniqueness on `[0, ∞)`,
closed-form displacement and velocity formulas, convergence to unity, first positive stationary
point `π / b`, global maximum attainment on `[0, ∞)`, and exact overshoot `exp (-πζ / √(1 - ζ²))`.
-/

namespace ControlTheory.UnderdampedStep

open Filter Set
open scoped Topology

private theorem solution_unique {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ)
    {x v y u : ℝ → ℝ} (hx : IsSolution ω ζ x v) (hy : IsSolution ω ζ y u) :
    EqOn y x (Ici 0) ∧ EqOn u v (Ici 0) := by
  let d : ℝ → ℝ := fun t => y t - x t
  let w : ℝ → ℝ := fun t => u t - v t
  let E : ℝ → ℝ := fun t => ω ^ 2 * (d t) ^ 2 + (w t) ^ 2
  have hE_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt E (-4 * ζ * ω * (w t) ^ 2) (Ici 0) t := by
    intro t ht
    have hd : HasDerivWithinAt d (w t) (Ici 0) t := (hy.2.2 t ht).1.sub (hx.2.2 t ht).1
    have hw : HasDerivWithinAt w (-2 * ζ * ω * w t - ω ^ 2 * d t) (Ici 0) t := by
      convert (hy.2.2 t ht).2.sub (hx.2.2 t ht).2 using 1
      dsimp only [d, w]
      ring
    have h1 : HasDerivWithinAt (fun s => ω ^ 2 * (d s) ^ 2)
        (ω ^ 2 * (2 * d t * w t)) (Ici 0) t := by
      have hsq : HasDerivWithinAt (fun s => (d s) ^ 2) (2 * d t * w t) (Ici 0) t := by
        convert hd.fun_mul hd using 1
        · funext s; ring
        · ring
      exact hsq.const_mul (ω ^ 2)
    have h2 : HasDerivWithinAt (fun s => (w s) ^ 2)
        (2 * w t * (-2 * ζ * ω * w t - ω ^ 2 * d t)) (Ici 0) t := by
      convert hw.fun_mul hw using 1
      · funext s; ring
      · ring
    convert h1.add h2 using 1
    ring
  have hE_anti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hE_deriv t ht).continuousWithinAt)
      (fun t ht => (hE_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      (fun t ht => by
        rw [((hE_deriv t (interior_subset ht)).mono interior_subset).hasDerivAt
            (isOpen_interior.mem_nhds ht) |>.deriv]
        nlinarith [mul_pos hζ hω, sq_nonneg (w t)])
  have hE0 : E 0 = 0 := by simp [E, d, w, hx.1, hx.2.1, hy.1, hy.2.1]
  have hE_zero : ∀ t ∈ Ici (0 : ℝ), E t = 0 := fun t ht => by
    have hle : E t ≤ 0 := hE0 ▸ hE_anti (le_refl (0 : ℝ)) ht ht
    have hnn : 0 ≤ E t := add_nonneg (mul_nonneg (sq_nonneg ω) (sq_nonneg (d t))) (sq_nonneg (w t))
    linarith
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hE := hE_zero t ht
    have hsq : ω ^ 2 * (d t) ^ 2 = 0 := by nlinarith [sq_nonneg (w t), sq_nonneg (d t)]
    have hd0 : d t = 0 := by
      rcases mul_eq_zero.mp hsq with hω0 | hd0
      · exact absurd (sq_eq_zero_iff.mp hω0) hω.ne'
      · exact sq_eq_zero_iff.mp hd0
    exact sub_eq_zero.mp hd0
  · have hE := hE_zero t ht
    have hw0 : w t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ω, sq_nonneg (d t)])
    exact sub_eq_zero.mp hw0

private theorem response_tendsto_one {a b : ℝ} (ha : 0 < a) :
    Tendsto (response a b) atTop (𝓝 1) := by
  have hzero : Tendsto (fun t => response a b t - 1) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t => Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)))
    have hbd : Tendsto (fun t => (1 + |a / b|) * Real.exp (-a * t)) atTop (𝓝 0) := by
      simpa using hexp.const_mul (1 + |a / b|)
    refine squeeze_zero_norm (fun t => ?_) hbd
    rw [Real.norm_eq_abs]
    have hre : response a b t - 1 =
        -(Real.exp (-a * t) * (Real.cos (b * t) + (a / b) * Real.sin (b * t))) := by
      unfold response; ring
    rw [hre, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htrig : |Real.cos (b * t) + (a / b) * Real.sin (b * t)| ≤ 1 + |a / b| := by
      calc |Real.cos (b * t) + (a / b) * Real.sin (b * t)|
          ≤ |Real.cos (b * t)| + |(a / b) * Real.sin (b * t)| := abs_add_le _ _
        _ = |Real.cos (b * t)| + |a / b| * |Real.sin (b * t)| := by rw [abs_mul]
        _ ≤ 1 + |a / b| * 1 := add_le_add (Real.abs_cos_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = 1 + |a / b| := by ring
    simpa [mul_comm] using mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le
  simpa using hzero.add_const 1

private theorem response_add_period {a b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    response a b (t + 2 * Real.pi / b) - 1 =
      Real.exp (-a * (2 * Real.pi / b)) * (response a b t - 1) := by
  have harg : b * (t + 2 * Real.pi / b) = b * t + 2 * Real.pi := by
    field_simp [hb]
  unfold response
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hexp : Real.exp (-a * (t + 2 * Real.pi / b)) =
      Real.exp (-a * (2 * Real.pi / b)) * Real.exp (-a * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private theorem response_isMaxOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMaxOn (response a b) (Ici 0) (Real.pi / b) := by
  have hP : 0 < 2 * Real.pi / b := div_pos (mul_pos two_pos Real.pi_pos) hb
  have hpi : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have hsq : 0 < (a ^ 2 + b ^ 2) / b := div_pos (by positivity) hb
  have hmono : MonotoneOn (response a b) (Icc 0 (Real.pi / b)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hasDerivAt_response a hb.ne' t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_response a hb.ne' t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hasDerivAt_response a hb.ne' t).deriv]
        rw [interior_Icc] at ht
        unfold velocity
        have hsin : 0 ≤ Real.sin (b * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hb.le ht.1.le)
            (by simpa [mul_comm b t] using (le_div_iff₀ hb).1 ht.2.le)
        exact mul_nonneg (mul_nonneg hsq.le (Real.exp_pos _).le) hsin)
  have hanti : AntitoneOn (response a b) (Icc (Real.pi / b) (2 * Real.pi / b)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hasDerivAt_response a hb.ne' t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_response a hb.ne' t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hasDerivAt_response a hb.ne' t).deriv]
        rw [interior_Icc] at ht
        unfold velocity
        have h1 : Real.pi ≤ b * t := by
          simpa [mul_comm b t] using (div_le_iff₀ hb).1 ht.1.le
        have h2 : b * t ≤ 2 * Real.pi := by
          simpa [mul_comm b t] using (le_div_iff₀ hb).1 ht.2.le
        have hsin : Real.sin (b * t) ≤ 0 := by
          have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := b * t - Real.pi)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsq.le (Real.exp_pos _).le) hsin)
  have hbase : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi / b),
      response a b s ≤ response a b (Real.pi / b) := by
    intro s hs
    have hpi_le : Real.pi / b ≤ 2 * Real.pi / b := by
      rw [mul_div_assoc]; linarith [hpi]
    rcases le_total s (Real.pi / b) with hle | hle
    · exact hmono ⟨hs.1, hle⟩ ⟨hpi.le, le_rfl⟩ hle
    · exact hanti ⟨le_rfl, hpi_le⟩ ⟨hle, hs.2⟩ hle
  have hstep : ∀ (n : ℕ) (s : ℝ),
      response a b (s + n * (2 * Real.pi / b)) - 1 =
        (Real.exp (-a * (2 * Real.pi / b))) ^ n * (response a b s - 1) := by
    intro n s
    induction n with
    | zero => simp
    | succ n ih =>
      have hre : s + ↑(n + 1) * (2 * Real.pi / b) =
          (s + ↑n * (2 * Real.pi / b)) + 2 * Real.pi / b := by
        push_cast; ring
      rw [hre, response_add_period hb.ne', ih, pow_succ']
      ring
  intro t ht
  set n : ℕ := ⌊t / (2 * Real.pi / b)⌋₊
  set s : ℝ := t - n * (2 * Real.pi / b)
  have ht_eq : t = s + n * (2 * Real.pi / b) := by dsimp only [s]; ring
  have hs0 : 0 ≤ s := by
    dsimp only [s, n]
    have hfl := Nat.floor_le (div_nonneg ht hP.le)
    have := (le_div_iff₀ hP).mp hfl
    linarith
  have hsP : s ≤ 2 * Real.pi / b := by
    dsimp only [s, n]
    have hfl := Nat.lt_floor_add_one (t / (2 * Real.pi / b))
    have := (div_lt_iff₀ hP).mp hfl
    linarith
  have hdec_pos : 0 ≤ Real.exp (-a * (2 * Real.pi / b)) := (Real.exp_pos _).le
  have hdec_le : Real.exp (-a * (2 * Real.pi / b)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hpow_le : (Real.exp (-a * (2 * Real.pi / b))) ^ n ≤ 1 :=
    pow_le_one₀ hdec_pos hdec_le
  have hpeak_nn : 0 ≤ response a b (Real.pi / b) - 1 := by
    rw [response_at_pi_div a hb.ne']
    linarith [Real.exp_pos (-a * (Real.pi / b))]
  have hdiff : response a b t - 1 ≤ response a b (Real.pi / b) - 1 := by
    rw [ht_eq, hstep n s]
    calc (Real.exp (-a * (2 * Real.pi / b))) ^ n * (response a b s - 1)
        ≤ (Real.exp (-a * (2 * Real.pi / b))) ^ n * (response a b (Real.pi / b) - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hbase s ⟨hs0, hsP⟩) 1)
            (pow_nonneg hdec_pos n)
      _ ≤ 1 * (response a b (Real.pi / b) - 1) :=
          mul_le_mul_of_nonneg_right hpow_le hpeak_nn
      _ = response a b (Real.pi / b) - 1 := one_mul _
  exact (sub_le_sub_iff_right 1).mp hdiff

/-- **Step response and overshoot of an underdamped second-order system.** At natural
angular frequency `ω > 0` and damping ratio `0 < ζ < 1`, the unit-step equation
`x'' + 2ζω x' + ω²x = ω²` with `x(0) = x'(0) = 0` has a unique displacement and
velocity on the nonnegative half-line (including right derivatives at zero).
For `r = √(1 - ζ²)` and `b = ω r`, the displacement is
`1 - exp (-ζω t) * (cos (b t) + (ζ / r) * sin (b t))`, equivalently
`1 - (exp (-ζω t) / r) * sin (b t + arccos ζ)`. Its velocity is
`(ω / r) * exp (-ζω t) * sin (b t)`. The displacement tends to one. It attains its
maximum on the half-line at its first positive stationary point `π / b`, with overshoot
`exp (-πζ / r)`.
See Åström and Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25)
and Table 7.1. -/
public theorem solution_and_overshoot {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    let r := Real.sqrt (1 - ζ ^ 2)
    let b := frequency ω ζ
    let a := ζ * ω
    let x := response a b
    let v := velocity a b
    IsSolution ω ζ x v ∧
      (∀ y u : ℝ → ℝ, IsSolution ω ζ y u → EqOn y x (Ici 0) ∧ EqOn u v (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t = 1 - Real.exp (-a * t) * (Real.cos (b * t) + (ζ / r) * Real.sin (b * t)) ∧
        x t = 1 - (Real.exp (-a * t) / r) * Real.sin (b * t + Real.arccos ζ) ∧
        v t = (ω / r) * Real.exp (-a * t) * Real.sin (b * t)) ∧
      Tendsto x atTop (𝓝 1) ∧
      IsLeast {t : ℝ | 0 < t ∧ v t = 0} (Real.pi / b) ∧
      (Real.pi / b) ∈ Ici (0 : ℝ) ∧ IsMaxOn x (Ici 0) (Real.pi / b) ∧
      x (Real.pi / b) - 1 = Real.exp (-(Real.pi * ζ) / r) := by
  intro r b a x v
  have hr_sq : 0 < 1 - ζ ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.2 hr_sq
  have hb : 0 < b := frequency_pos hω hζ hζ₁
  have ha : 0 < a := mul_pos hζ hω
  have hsol : IsSolution ω ζ x v := response_isSolution hω hζ hζ₁
  refine ⟨hsol, fun y u hy => solution_unique hω hζ hsol hy, fun t _ => ⟨?_, ?_, ?_⟩,
    response_tendsto_one ha, isLeast_positive_velocity_zero a hb, (div_pos Real.pi_pos hb).le,
    response_isMaxOn ha hb, ?_⟩
  · dsimp only [x, a, b, r]
    unfold response frequency
    have hratio : ζ * ω / (ω * Real.sqrt (1 - ζ ^ 2)) = ζ / Real.sqrt (1 - ζ ^ 2) := by
      field_simp [hω.ne']
    rw [hratio]
  · exact response_eq_phase hω hζ hζ₁ t
  · dsimp only [v, a, b, r]
    unfold velocity frequency
    have hcoeff : ((ζ * ω) ^ 2 + (ω * Real.sqrt (1 - ζ ^ 2)) ^ 2) /
        (ω * Real.sqrt (1 - ζ ^ 2)) = ω / Real.sqrt (1 - ζ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr_sq.le]
      field_simp [hω.ne', hr.ne']
      ring
    rw [hcoeff]
  · dsimp only [x, a, b, r]
    rw [response_at_pi_div (ζ * ω) hb.ne']
    have hexp : -(ζ * ω) * (Real.pi / frequency ω ζ) = -(Real.pi * ζ) / Real.sqrt (1 - ζ ^ 2) := by
      unfold frequency
      field_simp [hω.ne', hr.ne']
    rw [hexp]
    ring

end ControlTheory.UnderdampedStep
