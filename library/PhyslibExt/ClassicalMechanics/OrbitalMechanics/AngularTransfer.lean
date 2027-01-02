/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy released by an outward transfer of angular momentum

The two initial and two final circular frequencies bound the loss of orbital energy.

## i. Overview

For a radial potential per unit mass, the derivative of specific energy is the circular
frequency times the derivative of specific angular momentum. Cauchy's mean value theorem
therefore evaluates the energy change on each radial interval at an interior frequency.
The outer orbit gains energy, so its increment is subtracted from the inner orbit's loss.

## ii. Key results

* `AngularTransfer.energy_loss_bounds_general` compares two radial intervals.
* `AngularTransfer.energy_loss_bounds` specializes to an outward transfer between two masses.

## iii. Table of contents

* A. Circular orbits and the energy increment
* B. Two orbits exchanging angular momentum

## iv. References

The bounds are derived here. We use `Real.sq_sqrt`, `differentiableAt_of_deriv_ne_zero`
and `exists_ratio_hasDerivAt_eq_ratio_slope` from Mathlib. The references below the
outward-transfer statement concern only the physical definitions and conventions.
-/

open Set

noncomputable section

namespace AngularTransfer

/-! ## A. Circular orbits and the energy increment -/

/-- Prograde circular frequency for a midplane potential `Φ` per unit mass at radius `r`. -/
@[expose] public def ω (Φ : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (deriv Φ r / r)

/-- Specific angular momentum of the circular orbit of radius `r`. -/
@[expose] public def momentum (Φ : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * ω Φ r

/-- Specific orbital energy, the potential plus half the squared circular speed. -/
@[expose] public def energy (Φ : ℝ → ℝ) (r : ℝ) : ℝ := Φ r + r ^ 2 * ω Φ r ^ 2 / 2

-- Writing the speed as h/r avoids needing a second derivative of the potential.
private lemma energy_deriv {Φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hp : 0 < deriv Φ r)
    (hh : 0 < deriv (momentum Φ) r) :
    HasDerivAt (energy Φ) (ω Φ r * deriv (momentum Φ) r) r := by
  have he : energy Φ = fun x => Φ x + (momentum Φ x / x) ^ 2 / 2 := by
    funext x
    by_cases hx : x = 0
    · simp [hx, energy]
    rw [energy, momentum]
    field_simp
  have hω : deriv Φ r = r * ω Φ r ^ 2 := by
    rw [ω, Real.sq_sqrt (div_pos hp hr).le, mul_div_cancel₀ _ hr.ne']
  have hd := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  have hm := (differentiableAt_of_deriv_ne_zero hh.ne').hasDerivAt
  have hv := hm.fun_div (hasDerivAt_id r) hr.ne'
  rw [he]
  convert! hd.fun_add ((hv.fun_pow 2).div_const 2) using 1
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, hω, momentum]
  field_simp
  ring

private lemma energy_increment {Φ : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (h : ∀ x ∈ J, 0 < x ∧ 0 < deriv Φ x ∧ 0 < deriv (momentum Φ) x)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    ∃ c ∈ Ioo a b, energy Φ b - energy Φ a = (momentum Φ b - momentum Φ a) * ω Φ c := by
  have hsub : Icc a b ⊆ J := hJ.ordConnected.out ha hb
  have dh (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (momentum Φ) (deriv (momentum Φ) x) x :=
    (differentiableAt_of_deriv_ne_zero (h x (hsub hx)).2.2.ne').hasDerivAt
  have de (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (energy Φ) (ω Φ x * deriv (momentum Φ) x) x := by
    obtain ⟨hx', hp, hm⟩ := h x (hsub hx)
    exact energy_deriv hx' hp hm
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (energy Φ)
    (fun x => ω Φ x * deriv (momentum Φ) x) hab
    (fun x hx => (de x hx).continuousAt.continuousWithinAt)
    (fun x hx => de x (Ioo_subset_Icc_self hx)) (momentum Φ) (deriv (momentum Φ))
    (fun x hx => (dh x hx).continuousAt.continuousWithinAt)
    (fun x hx => dh x (Ioo_subset_Icc_self hx))
  refine ⟨c, hc, mul_right_cancel₀ (h c (hsub (Ioo_subset_Icc_self hc))).2.2.ne' ?_⟩
  rw [mul_assoc]
  exact he.symm

/-! ## B. Two orbits exchanging angular momentum -/

/-- **Energy comparison on two radial intervals.** On a convex set of positive radii,
suppose the potential and specific angular momentum have positive derivatives and the
circular frequency is strictly decreasing. Let `s < r` and `t < u` be two pairs of radii
in the set. If the respective specific angular momentum increments scaled by `m` and `n`
are both `L > 0`, the difference of the scaled energy increments is strictly between
`L (ω(r) − ω(t))` and `L (ω(s) − ω(u))`. The two intervals need not be disjoint. -/
public lemma energy_loss_bounds_general (Φ : ℝ → ℝ) (J : Set ℝ) (hJ : Convex ℝ J)
    (h : ∀ x ∈ J, 0 < x ∧ 0 < deriv Φ x ∧ 0 < deriv (momentum Φ) x)
    (hω : StrictAntiOn (ω Φ) J) (m n s r t u L : ℝ)
    (hs : s ∈ J) (hr : r ∈ J) (ht : t ∈ J) (hu : u ∈ J)
    (hsr : s < r) (htu : t < u) (hL : 0 < L)
    (hm : L = m * (momentum Φ r - momentum Φ s))
    (hn : L = n * (momentum Φ u - momentum Φ t)) :
    let loss := m * (energy Φ r - energy Φ s) + n * (energy Φ t - energy Φ u)
    L * (ω Φ r - ω Φ t) < loss ∧ loss < L * (ω Φ s - ω Φ u) := by
  obtain ⟨a, ha, h₁⟩ := energy_increment hJ h hs hr hsr
  obtain ⟨b, hb, h₂⟩ := energy_increment hJ h ht hu htu
  have haJ := hJ.ordConnected.out hs hr (Ioo_subset_Icc_self ha)
  have hbJ := hJ.ordConnected.out ht hu (Ioo_subset_Icc_self hb)
  have he : m * (energy Φ r - energy Φ s) + n * (energy Φ t - energy Φ u) =
      L * (ω Φ a - ω Φ b) := by
    rw [← neg_sub (energy Φ u) (energy Φ t), h₁, h₂, mul_neg,
      ← mul_assoc, ← mul_assoc, ← hm, ← hn, mul_sub, sub_eq_add_neg]
  dsimp only
  rw [he]
  exact ⟨mul_lt_mul_of_pos_left (sub_lt_sub (hω haJ hr ha.2) (hω ht hbJ hb.1)) hL,
    mul_lt_mul_of_pos_left (sub_lt_sub (hω hs haJ ha.1) (hω hbJ hu hb.2)) hL⟩

/-- **Energy released by an outward transfer of angular momentum.** On an open interval
`J` of positive radii let the midplane potential `Φ` per unit mass be twice continuously
differentiable with `Φ′ > 0`. Suppose the specific angular momentum has positive derivative
and the circular frequency `ω` is strictly decreasing on `J`. Two positive masses `m` and
`n` move between circular orbits in `J`, the inner mass from `r` to `s` and the outer from
`t` to `u`, with `s < r < t < u`. If the inner mass loses the same positive angular
momentum `L` that the outer mass gains, their total loss of orbital energy lies strictly
between `L (ω(r) − ω(t))` and `L (ω(s) − ω(u))`.

The open interval and smoothness hypotheses `_hopen` and `_hsmooth` are not needed for
the comparison: positivity of the two derivatives already gives differentiability of the
potential and momentum, and the circular speed is momentum per unit mass divided by radius.
The two transfer equations and `L > 0` suffice without separate mass signs `_hm`, `_hn`.
The initial ordering `_hrt` makes the lower bound positive but is not needed to bound the
loss between the two frequency differences.

The inequalities are derived here. The following references concern conventions only.

Source: [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1
(2022, §II, p. 2, (1)–(2) and angular momentum exchange convention; §III.A.1, (98) and
(102), p. 14)][armitage2022diskv1] (not read; unverified).

Source: [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1
(2016, §2.5, p. 6, (2.10), potential convention)][ogilvie2016afdv1] (not read; unverified). -/
public lemma energy_loss_bounds (Φ : ℝ → ℝ) (J : Set ℝ) (_hopen : IsOpen J)
    (hJ : Convex ℝ J) (_hsmooth : ContDiffOn ℝ 2 Φ J)
    (h : ∀ x ∈ J, 0 < x ∧ 0 < deriv Φ x ∧ 0 < deriv (momentum Φ) x)
    (hω : StrictAntiOn (ω Φ) J) (m n s r t u L : ℝ) (_hm : 0 < m) (_hn : 0 < n)
    (hs : s ∈ J) (hr : r ∈ J) (ht : t ∈ J) (hu : u ∈ J)
    (hsr : s < r) (_hrt : r < t) (htu : t < u) (hL : 0 < L)
    (hm : L = m * (momentum Φ r - momentum Φ s))
    (hn : L = n * (momentum Φ u - momentum Φ t)) :
    let loss := m * (energy Φ r - energy Φ s) + n * (energy Φ t - energy Φ u)
    L * (ω Φ r - ω Φ t) < loss ∧ loss < L * (ω Φ s - ω Φ u) :=
  energy_loss_bounds_general Φ J hJ h hω m n s r t u L hs hr ht hu hsr htu hL hm hn

end AngularTransfer
