/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.ConservativeForceWork
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

namespace WantedExt.Physics

/-- Let `s` be the downslope coordinate, with derivative `v u` at every point `u` between `0`
and `t`, and suppose `v` is integrable on that interval. For constant downslope force `m *
g * sin α`, the work `∫ u in 0..t, m * g * sin α * v u` equals `m * g * h`, where `h = (s
t - s 0) * sin α` is the signed vertical drop. -/
public theorem rolling_gravity_work (m g α t : ℝ) (s v : ℝ → ℝ)
    (hs : ∀ u ∈ Set.uIcc 0 t, HasDerivAt s (v u) u)
    (hv : IntervalIntegrable v volume 0 t) :
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
      m * g * ((s t - s 0) * Real.sin α) := by
  have hgrad : ∀ x : ℝ,
      HasFDerivAt (fun y : ℝ => -(m * g * Real.sin α) * y)
        (innerSL ℝ (-(m * g * Real.sin α))) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul (-(m * g * Real.sin α))).hasFDerivAt
      using 1 <;> ext <;> simp [innerSL_apply_apply]
  have hw := EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt
    (U := fun x : ℝ => -(m * g * Real.sin α) * x)
    (g := fun _ : ℝ => -(m * g * Real.sin α))
    (F := fun _ : ℝ => m * g * Real.sin α)
    (γ := s) (γ' := v) (a := 0) (b := t)
    (fun _ => by simp) hgrad hs (by simpa [real_inner_comm, mul_comm] using
      (hv.const_mul (m * g * Real.sin α)))
  calc
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
        ∫ u in (0 : ℝ)..t, inner ℝ (m * g * Real.sin α) (v u) := by
      congr 1
      ext u
      simp [mul_comm]
    _ = -(-(m * g * Real.sin α) * s t - -(m * g * Real.sin α) * s 0) := hw
    _ = m * g * ((s t - s 0) * Real.sin α) := by ring

/-- Rolling without slipping down a fixed inclined plane, in the scalar Newton–Euler model.
The body is rigid and axisymmetric, its centre of mass lies on its symmetry axis, and its
contact circle has radius `R`. The axis stays horizontal and perpendicular to steepest descent.
These geometric assumptions reduce the motion to downslope centre coordinate `s`, velocity
`v`, axial angular velocity `ω`, acceleration `a`, and angular acceleration `β`; `f` is the
signed upslope friction force. The derivative hypotheses describe the motion for `t ≥ 0`.
The contact slip velocity is `v - R * ω`, so `hRolling` expresses stationary contact.
`hForce` and `hTorque` are the tangential force and axial torque balances under uniform gravity,
with no rolling resistance or other applied force or torque. The normal reaction is
`N = m * g * cos α`. A static friction coefficient is nonnegative, and sticking is possible
precisely when the required contact force satisfies `|f| ≤ μs * N`.

With positive mass, radius and gravity, nonnegative axial inertia and `0 < α < π / 2`, set
`k = I / (m * R ^ 2)`. The downslope acceleration is constant, `g * sin α / (1 + k)`; the
required upslope friction is `k * m * g * sin α / (1 + k)`, and its static friction bound holds
iff `μs ≥ k * tan α / (1 + k)`. Starting from rest, a height drop `h ≥ 0` gives
`v ^ 2 = 2 * g * h / (1 + k)` and the nonnegative speed `sqrt (2 * g * h / (1 + k))`.
The inertias `m * R ^ 2`, `(1 / 2) * m * R ^ 2`, and `(2 / 5) * m * R ^ 2` give respectively
`k = 1`, `1 / 2`, and `2 / 5` for a thin hoop, uniform solid cylinder, and uniform solid sphere.

Sources: W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax (2016),
Section 11.1, Example 11.1, Eq. (11.4), and “Conservation of Mechanical Energy in Rolling
Motion”, https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion;
R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (2010), Section 19-4, https://www.feynmanlectures.caltech.edu/I_19.html.
The gravitational work used in the energy argument is `rolling_gravity_work`, a specialization
of `EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt`. -/
public theorem rolling_without_slipping_inclined_plane
    (m R I g α : ℝ) (hm : 0 < m) (hR : 0 < R) (hI : 0 ≤ I) (hg : 0 < g)
    (hα : 0 < α) (hα_lt : α < Real.pi / 2)
    (s v ω a β f : ℝ → ℝ)
    (hs : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t)
    (hv : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t)
    (hRolling : ∀ t : ℝ, 0 ≤ t → v t - R * ω t = 0)
    (hForce : ∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t)
    (hTorque : ∀ t : ℝ, 0 ≤ t → I * β t = R * f t) :
    let k := I / (m * R ^ 2)
    let N := m * g * Real.cos α
    (∀ t : ℝ, 0 ≤ t → a t = g * Real.sin α / (1 + k) ∧ 0 < a t) ∧
    (∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t) ∧
    (∀ μs : ℝ, 0 ≤ μs →
      ((∀ t : ℝ, 0 ≤ t → |f t| ≤ μs * N) ↔ k * Real.tan α / (1 + k) ≤ μs)) ∧
    (v 0 = 0 → ∀ t : ℝ, 0 ≤ t →
      0 ≤ v t ∧ ∀ h : ℝ, 0 ≤ h → h = (s t - s 0) * Real.sin α →
        v t ^ 2 = 2 * g * h / (1 + k) ∧ v t = Real.sqrt (2 * g * h / (1 + k))) ∧
    (I = m * R ^ 2 → k = 1) ∧
    (I = (1 / 2) * m * R ^ 2 → k = 1 / 2) ∧
    (I = (2 / 5) * m * R ^ 2 → k = 2 / 5) := by
  intro k N
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hmR2 : 0 < m * R ^ 2 := by positivity
  have hk_nonneg : 0 ≤ k := div_nonneg hI hmR2.le
  have h1k_pos : 0 < 1 + k := by linarith
  have hN_pos : 0 < N := by positivity
  -- Differentiate `v - R * ω = 0` on `[0, ∞)` to get `a t = R * β t`.
  have ha_eq_Rβ : ∀ t : ℝ, 0 ≤ t → a t = R * β t := by
    intro t ht
    have hd1 : HasDerivWithinAt (fun u => v u - R * ω u) (a t - R * β t) (Set.Ici 0) t :=
      ((hv t ht).sub ((hω t ht).const_mul R)).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (fun u => v u - R * ω u) 0 (Set.Ici 0) t :=
      (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).congr
        (fun u hu => hRolling u hu) (hRolling t ht)
    have huniq : a t - R * β t = 0 :=
      (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (hd0.derivWithin (uniqueDiffOn_Ici 0 t ht))
    linarith
  -- Solve Newton–Euler equations for `a t` and `f t`.
  have ha_eq : ∀ t : ℝ, 0 ≤ t → a t = g * Real.sin α / (1 + k) := by
    intro t ht
    have hF := hForce t ht
    have hT := hTorque t ht
    have hRβ := ha_eq_Rβ t ht
    have hcomb : (m * R ^ 2 + I) * a t = m * R ^ 2 * (g * Real.sin α) := by
      have h1 : R ^ 2 * (m * a t) = R ^ 2 * (m * g * Real.sin α - f t) :=
        congrArg (R ^ 2 * ·) hF
      have h2 : I * a t = R ^ 2 * f t := by
        calc
          I * a t = I * (R * β t) := by rw [hRβ]
          _ = R * (I * β t) := by ring
          _ = R * (R * f t) := by rw [hT]
          _ = R ^ 2 * f t := by ring
      linarith
    have h1k_eq : 1 + k = (m * R ^ 2 + I) / (m * R ^ 2) := by
      dsimp only [k]
      field_simp [hmR2.ne']
    rw [h1k_eq, div_div_eq_mul_div, eq_div_iff (by linarith : m * R ^ 2 + I ≠ 0)]
    linarith
  have ha_pos : ∀ t : ℝ, 0 ≤ t → 0 < a t := by
    intro t ht
    rw [ha_eq t ht]
    positivity
  have hf_eq : ∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) := by
    intro t ht
    have hF := hForce t ht
    rw [ha_eq t ht] at hF
    have hf1 : f t = m * g * Real.sin α - m * (g * Real.sin α / (1 + k)) := by linarith
    rw [hf1]
    field_simp [h1k_pos.ne']
    ring
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro t ht
    rw [hf_eq t ht]
    positivity
  refine ⟨fun t ht => ⟨ha_eq t ht, ha_pos t ht⟩,
    fun t ht => ⟨hf_eq t ht, hf_nonneg t ht⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Static friction threshold `|f t| ≤ μs * N ↔ k * tan α / (1 + k) ≤ μs`.
    intro μs _
    have hval : ∀ t : ℝ, 0 ≤ t → |f t| = k * m * g * Real.sin α / (1 + k) := fun t ht => by
      rw [abs_of_nonneg (hf_nonneg t ht), hf_eq t ht]
    have heq_iff : k * m * g * Real.sin α / (1 + k) ≤ μs * N ↔ k * Real.tan α / (1 + k) ≤ μs := by
      rw [← div_le_iff₀ hN_pos, Real.tan_eq_sin_div_cos]
      have hratio : k * m * g * Real.sin α / (1 + k) / N =
          k * (Real.sin α / Real.cos α) / (1 + k) := by
        dsimp only [N]
        field_simp [hm.ne', hg.ne', hcos.ne', h1k_pos.ne']
      rw [hratio]
    constructor
    · intro h
      have h0 := h 0 le_rfl
      rw [hval 0 le_rfl] at h0
      exact heq_iff.mp h0
    · intro h t ht
      rw [hval t ht]
      exact heq_iff.mpr h
  · -- Starting from rest: `v t ≥ 0` and energy-speed law `v t ^ 2 = 2 * g * h / (1 + k)`.
    intro hv0 t ht
    let a₀ := g * Real.sin α / (1 + k)
    have hv_formula : v t = a₀ * t := by
      have hd : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun r => v r - a₀ * r) 0 (Set.Ici 0) u := by
        intro u hu
        have h1 : HasDerivAt (fun r => v r - a₀ * r) (a u - a₀) u := by
          simpa using (hv u hu).fun_sub ((hasDerivAt_id' u).const_mul a₀)
        rw [ha_eq u hu, sub_self] at h1
        exact h1.hasDerivWithinAt
      have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hd u hu).hasFDerivWithinAt.differentiableWithinAt)
        (fun u hu => by
          simpa using (hd u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu))
        ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      simp only [hv0, mul_zero, sub_zero] at hconst
      linarith
    have hv_nonneg : 0 ≤ v t := by
      rw [hv_formula]
      exact mul_nonneg (by dsimp only [a₀]; positivity) ht
    refine ⟨hv_nonneg, fun h _ hh => ?_⟩
    have hE : (1 + k) * v t ^ 2 - 2 * g * ((s t - s 0) * Real.sin α) = 0 := by
      let E : ℝ → ℝ := fun r => (1 + k) * v r ^ 2 - 2 * g * ((s r - s 0) * Real.sin α)
      have hdE : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E 0 (Set.Ici 0) u := by
        intro u hu
        have h1 : HasDerivAt (fun r => (1 + k) * v r ^ 2) ((1 + k) * (2 * v u * a u)) u := by
          have hsq : HasDerivAt (fun r => v r ^ 2) (2 * v u * a u) u := by
            have hmul := (hv u hu).mul (hv u hu)
            convert hmul using 1
            · ext r; simp [Pi.mul_apply, sq]
            · ring
          exact hsq.const_mul (1 + k)
        have h2 : HasDerivAt (fun r => 2 * g * ((s r - s 0) * Real.sin α))
            (2 * g * (v u * Real.sin α)) u := by
          have hs' : HasDerivAt (fun r => (s r - s 0) * Real.sin α) (v u * Real.sin α) u :=
            ((hs u hu).sub_const (s 0)).mul_const (Real.sin α)
          exact hs'.const_mul (2 * g)
        have hsub := h1.fun_sub h2
        have hzero : (1 + k) * (2 * v u * a u) - 2 * g * (v u * Real.sin α) = 0 := by
          rw [ha_eq u hu]
          field_simp [h1k_pos.ne']
          ring
        rw [hzero] at hsub
        exact hsub.hasDerivWithinAt
      have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hdE u hu).hasFDerivWithinAt.differentiableWithinAt)
        (fun u hu => by
          simpa using (hdE u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu))
        ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      simpa [E, hv0] using hconst
    have hv2 : v t ^ 2 = 2 * g * h / (1 + k) := by
      rw [hh, eq_div_iff h1k_pos.ne']
      linarith
    refine ⟨hv2, ?_⟩
    rw [← hv2, Real.sqrt_sq hv_nonneg]
  · intro hIeq; dsimp only [k]; rw [hIeq]; field_simp [hmR2.ne']
  · intro hIeq; dsimp only [k]; rw [hIeq]; field_simp [hmR2.ne']
  · intro hIeq; dsimp only [k]; rw [hIeq]; field_simp [hmR2.ne']

end WantedExt.Physics
