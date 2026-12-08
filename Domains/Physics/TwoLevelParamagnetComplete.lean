/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.MeanValue

/-! # Magnetization of a two-level paramagnet and Curie's law -/

open Asymptotics Filter Topology

namespace WantedExt.Physics

open Real

private lemma tanh_eq_one_sub (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have hpos : 0 < exp x := exp_pos x
  have h1 : exp x + exp (-x) ≠ 0 := by positivity
  have h2 : exp (2 * x) + 1 ≠ 0 := by positivity
  have hexp2 : exp (2 * x) = exp x * exp x := by
    rw [two_mul, exp_add]
  have hinv : exp (-x) = (exp x)⁻¹ := exp_neg x
  rw [hexp2, hinv]
  field_simp [h1, h2, hpos.ne']
  ring

private lemma strictMono_tanh : StrictMono tanh := by
  intro a b hab
  rw [tanh_eq_one_sub a, tanh_eq_one_sub b]
  have h1 : exp (2 * a) + 1 < exp (2 * b) + 1 := by
    gcongr
  have hpos : 0 < exp (2 * a) + 1 := by positivity
  have hdiv : 2 / (exp (2 * b) + 1) < 2 / (exp (2 * a) + 1) :=
    div_lt_div_of_pos_left two_pos hpos h1
  linarith

private lemma abs_tanh_lt_one (x : ℝ) : |tanh x| < 1 := by
  rw [abs_lt, tanh_eq_sinh_div_cosh]
  have hc : 0 < cosh x := cosh_pos x
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
  rw [sinh_eq, cosh_eq]
  have h1 : 0 < exp x := exp_pos x
  have h2 : 0 < exp (-x) := exp_pos (-x)
  constructor <;> linarith

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / (cosh x) ^ 2) x := by
  have heq : (fun y : ℝ => 1 - 2 / (exp (2 * y) + 1)) = tanh := by
    ext y; exact (tanh_eq_one_sub y).symm
  have hd1 : HasDerivAt (fun y : ℝ => exp (2 * y) + 1) (exp (2 * x) * 2) x := by
    have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    simpa using (h2x.exp).add_const (1 : ℝ)
  have hden : exp (2 * x) + 1 ≠ 0 := by positivity
  have hd2 : HasDerivAt (fun y : ℝ => 1 - 2 / (exp (2 * y) + 1))
      (0 - (0 * (exp (2 * x) + 1) - 2 * (exp (2 * x) * 2)) / (exp (2 * x) + 1) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (2 : ℝ)).div hd1 hden)
  have hval : 0 - (0 * (exp (2 * x) + 1) - 2 * (exp (2 * x) * 2)) / (exp (2 * x) + 1) ^ 2 =
      1 / (cosh x) ^ 2 := by
    rw [cosh_eq]
    have hpos : 0 < exp x := exp_pos x
    have hc : exp x + exp (-x) ≠ 0 := by positivity
    have hexp2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
    have hinv : exp (-x) = (exp x)⁻¹ := exp_neg x
    rw [hexp2, hinv]
    field_simp [hden, hc, hpos.ne']
    ring
  rw [heq, hval] at hd2
  exact hd2

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have hmono : Monotone (fun t : ℝ => t - tanh t) := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub (fun t => (hasDerivAt_tanh t).differentiableAt)
    · intro t
      have hd : HasDerivAt (fun u : ℝ => u - tanh u) (1 - 1 / (cosh t) ^ 2) t :=
        (hasDerivAt_id t).sub (hasDerivAt_tanh t)
      rw [hd.deriv]
      have hsq : 1 ≤ (cosh t) ^ 2 := by
        nlinarith [cosh_sq_sub_sinh_sq t, sq_nonneg (sinh t)]
      have hpos : 0 < (cosh t) ^ 2 := by positivity
      rw [sub_nonneg, div_le_one hpos]
      exact hsq
  have h0 : (0 : ℝ) - tanh 0 ≤ x - tanh x := hmono hx
  simp [tanh_zero] at h0
  linarith

private lemma nonneg_tanh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  have h := strictMono_tanh.monotone hx
  rwa [tanh_zero] at h

private lemma self_sub_tanh_le_cube_div_three {x : ℝ} (hx : 0 ≤ x) :
    x - tanh x ≤ x ^ 3 / 3 := by
  have hmono : MonotoneOn (fun t : ℝ => t ^ 3 / 3 - (t - tanh t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 3).div_const 3).sub
        (continuous_id.sub (continuous_iff_continuousAt.mpr fun t =>
          (hasDerivAt_tanh t).continuousAt))).continuousOn
    · intro t _
      exact (((hasDerivAt_pow 3 t).div_const 3).sub
        ((hasDerivAt_id t).sub (hasDerivAt_tanh t))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - (u - tanh u))
          (3 * t ^ 2 / 3 - (1 - 1 / (cosh t) ^ 2)) t :=
        ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).sub (hasDerivAt_tanh t))
      rw [hd.deriv]
      have h1 : 1 - 1 / (cosh t) ^ 2 = (tanh t) ^ 2 := by
        rw [tanh_eq_sinh_div_cosh]
        have hc : cosh t ≠ 0 := (cosh_pos t).ne'
        have hcs := cosh_sq_sub_sinh_sq t
        field_simp [hc]
        nlinarith
      rw [h1]
      have htanh0 : 0 ≤ tanh t := nonneg_tanh_of_nonneg ht0
      have htanhle : tanh t ≤ t := tanh_le_self_of_nonneg ht0
      have hsq : (tanh t) ^ 2 ≤ t ^ 2 := by nlinarith
      linarith
  have h0 : (0 : ℝ) ^ 3 / 3 - (0 - tanh 0) ≤ x ^ 3 / 3 - (x - tanh x) :=
    hmono (le_refl (0 : ℝ)) hx hx
  simp [tanh_zero] at h0
  linarith

private lemma abs_tanh_sub_self_le (x : ℝ) : |tanh x - x| ≤ |x| ^ 3 / 3 := by
  rcases le_total 0 x with hx | hx
  · have h1 : tanh x ≤ x := tanh_le_self_of_nonneg hx
    have h2 : x - tanh x ≤ x ^ 3 / 3 := self_sub_tanh_le_cube_div_three hx
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
    linarith
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 : tanh (-x) ≤ -x := tanh_le_self_of_nonneg hnx
    have h2 : -x - tanh (-x) ≤ (-x) ^ 3 / 3 := self_sub_tanh_le_cube_div_three hnx
    rw [tanh_neg] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hx]
    linarith

private lemma tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - 2 / (exp (2 * x) + 1)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hexp : Tendsto (fun x : ℝ => exp (2 * x) + 1) atTop atTop :=
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hexp
  have heq : (fun x : ℝ => 1 - 2 / (exp (2 * x) + 1)) = tanh := by
    ext x; exact (tanh_eq_one_sub x).symm
  simpa [heq] using h1

/-- Let `N > 0` independent magnetic moments per unit volume have two states, indexed by the sign
`s ∈ {1, -1}`: moment component `s * μ₀` along a fixed axis, with `μ₀ > 0`, and energy
`-s * μ₀ * B`, where `B` is the component of the field along the same fixed axis. The moment
components, `B` and the magnetization `M` are all signed along that one axis, so for `B < 0` the
state `s = 1` has its moment against the field. At temperature `T > 0`, with
`k > 0` Boltzmann's constant, the occupation probabilities are the Boltzmann probabilities
`Chemistry.FiniteEnsembles.boltzmannProb` of the two energies at inverse temperature `1 / (k * T)`,
proportional to `exp (-(energy s) / (k * T))`; the two states are indexed by `Fin 2`, with signs
`![1, -1]`. The mean moment `⟨μ⟩` is the probability-weighted sum of the moment
components, and the magnetization is `M B = N * ⟨μ⟩`. Then for every `B`,
`⟨μ⟩ = μ₀ * tanh (μ₀ * B / (k * T))` and `M B = N * μ₀ * tanh (μ₀ * B / (k * T))`;
`M` is odd and strictly increasing, `|M B| < N * μ₀`, `M B → N * μ₀` as `B → ∞` and
`M B → -(N * μ₀)` as `B → -∞`, and `M B = N * μ₀ ^ 2 / (k * T) * B + O(B ^ 3)` as `B → 0`, with
`B` the variable, so the
weak-field susceptibility `N * μ₀ ^ 2 / (k * T)` is proportional to `1 / T` (Curie's law).

For an electron spin with `g`-factor `g`, `μ₀ = g * μ_B / 2` with `μ_B = q_e * ħ / (2 * m)`; the
statement takes `μ₀` as given. States of higher angular momentum are not covered.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 35-4, Eqs. (35.8)–(35.25). -/
public theorem twoLevel_paramagnet_magnetization {N μ₀ k T : ℝ} (hN : 0 < N)
    (hμ : 0 < μ₀) (hk : 0 < k) (hT : 0 < T) :
    let s : Fin 2 → ℝ := ![1, -1]
    let meanMoment : ℝ → ℝ := fun B =>
      ∑ i, Chemistry.FiniteEnsembles.boltzmannProb (fun j => -s j * μ₀ * B) (1 / (k * T)) i *
        (s i * μ₀)
    let M : ℝ → ℝ := fun B => N * meanMoment B
    (∀ B : ℝ, meanMoment B = μ₀ * tanh (μ₀ * B / (k * T)) ∧
      M B = N * μ₀ * tanh (μ₀ * B / (k * T))) ∧
    (∀ B : ℝ, M (-B) = -M B) ∧ StrictMono M ∧ (∀ B : ℝ, |M B| < N * μ₀) ∧
    Tendsto M atTop (𝓝 (N * μ₀)) ∧ Tendsto M atBot (𝓝 (-(N * μ₀))) ∧
    (fun B : ℝ => M B - N * μ₀ ^ 2 / (k * T) * B) =O[𝓝 0] fun B : ℝ => B ^ 3 := by
  intro s meanMoment M
  have hkT : 0 < k * T := mul_pos hk hT
  have hα : 0 < μ₀ / (k * T) := div_pos hμ hkT
  have hNμ : 0 < N * μ₀ := mul_pos hN hμ
  have hmean : ∀ B : ℝ, meanMoment B = μ₀ * tanh (μ₀ * B / (k * T)) := by
    intro B
    simp only [meanMoment, Chemistry.FiniteEnsembles.boltzmannProb,
      Chemistry.FiniteEnsembles.partitionFunction, Fin.sum_univ_two, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have harg0 : -(1 / (k * T)) * (-1 * μ₀ * B) = μ₀ * B / (k * T) := by ring
    have harg1 : -(1 / (k * T)) * (-(-1) * μ₀ * B) = -(μ₀ * B / (k * T)) := by ring
    rw [harg0, harg1, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have hZ : exp (μ₀ * B / (k * T)) + exp (-(μ₀ * B / (k * T))) ≠ 0 := by positivity
    field_simp [hZ]
    ring
  have hM : ∀ B : ℝ, M B = N * μ₀ * tanh (μ₀ * B / (k * T)) := by
    intro B
    simp only [M, hmean B]
    ring
  have hodd : ∀ B : ℝ, M (-B) = -M B := by
    intro B
    rw [hM (-B), hM B]
    have harg : μ₀ * (-B) / (k * T) = -(μ₀ * B / (k * T)) := by ring
    rw [harg, tanh_neg]
    ring
  have hmono : StrictMono M := by
    intro a b hab
    rw [hM a, hM b]
    apply mul_lt_mul_of_pos_left _ hNμ
    apply strictMono_tanh
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hμ) hkT
  have hbound : ∀ B : ℝ, |M B| < N * μ₀ := by
    intro B
    rw [hM B, abs_mul, abs_of_pos hNμ]
    calc
      N * μ₀ * |tanh (μ₀ * B / (k * T))| < N * μ₀ * 1 :=
        mul_lt_mul_of_pos_left (abs_tanh_lt_one _) hNμ
      _ = N * μ₀ := mul_one _
  have htop : Tendsto M atTop (𝓝 (N * μ₀)) := by
    have hlin : Tendsto (fun B : ℝ => μ₀ * B / (k * T)) atTop atTop := by
      have heq : (fun B : ℝ => μ₀ * B / (k * T)) = fun B => (μ₀ / (k * T)) * B := by
        ext B; ring
      rw [heq]
      exact tendsto_id.const_mul_atTop hα
    have hcomp : Tendsto (fun B : ℝ => N * μ₀ * tanh (μ₀ * B / (k * T))) atTop
        (𝓝 (N * μ₀ * 1)) :=
      tendsto_const_nhds.mul (tendsto_tanh_atTop.comp hlin)
    have heqM : (fun B : ℝ => N * μ₀ * tanh (μ₀ * B / (k * T))) = M := by
      ext B; exact (hM B).symm
    simpa [heqM] using hcomp
  have hbot : Tendsto M atBot (𝓝 (-(N * μ₀))) := by
    have hneg : Tendsto (fun B : ℝ => -M (-B)) atBot (𝓝 (-(N * μ₀))) :=
      (htop.comp tendsto_neg_atBot_atTop).neg
    have heq : (fun B : ℝ => -M (-B)) = M := by
      ext B
      rw [hodd B, neg_neg]
    rwa [heq] at hneg
  have hcurie : (fun B : ℝ => M B - N * μ₀ ^ 2 / (k * T) * B) =O[𝓝 0]
      fun B : ℝ => B ^ 3 := by
    refine IsBigO.of_bound (N * μ₀ * (μ₀ / (k * T)) ^ 3 / 3)
      (Eventually.of_forall fun B => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hM B]
    have hdiff : N * μ₀ * tanh (μ₀ * B / (k * T)) - N * μ₀ ^ 2 / (k * T) * B =
        N * μ₀ * (tanh (μ₀ * B / (k * T)) - μ₀ * B / (k * T)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hNμ]
    have hle := abs_tanh_sub_self_le (μ₀ * B / (k * T))
    have habs : |μ₀ * B / (k * T)| ^ 3 = (μ₀ / (k * T)) ^ 3 * |B ^ 3| := by
      have heq : μ₀ * B / (k * T) = (μ₀ / (k * T)) * B := by ring
      rw [heq, abs_mul, abs_of_pos hα, mul_pow, abs_pow]
    rw [habs] at hle
    calc
      N * μ₀ * |tanh (μ₀ * B / (k * T)) - μ₀ * B / (k * T)|
          ≤ N * μ₀ * ((μ₀ / (k * T)) ^ 3 * |B ^ 3| / 3) :=
        mul_le_mul_of_nonneg_left hle hNμ.le
      _ = N * μ₀ * (μ₀ / (k * T)) ^ 3 / 3 * |B ^ 3| := by ring
  exact ⟨fun B => ⟨hmean B, hM B⟩, hodd, hmono, hbound, htop, hbot, hcurie⟩

end WantedExt.Physics
