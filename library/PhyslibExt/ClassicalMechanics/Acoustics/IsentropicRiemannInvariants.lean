/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Riemann invariants of plane isentropic flow

## i. Overview

Let the velocity `u` and the density `ρ` be a C¹ solution of the plane isentropic Euler equations on
an open set, with `ρ` in an open interval `I` of positive numbers on which the pressure law `p` is
C¹ with `p' > 0`. Let `c = √p'` be the sound speed, and for `r` in `I` let `Q(r)` be the integral of
`c(s) / s` from a reference density in `I` to `r`. Then `u + σ Q(ρ)` with `σ = 1` or `σ = -1` is
constant along every C¹ path in the open set, over an interval of times, that has the velocity
`u + σ c(ρ)`.

The derivative of the invariant along the path is a combination of the first derivatives of `u` and
`ρ`. It is zero by the equations for the mass and the momentum and by `c² = p'` and `σ² = 1`. The
separate C¹ hypothesis on the path is not used: its derivative within the time interval already
suffices for the chain rule.

## ii. Key results

- `WantedExt.Physics.riemannInvariant_eq_of_isentropicEuler`: the two Riemann invariants.

## iii. Table of contents

- A. The theorem

## iv. References

- H. Lamb, *Hydrodynamics* (not read; unverified)
- D. Tong, *Fluid Mechanics*, Cambridge lecture notes (not read; unverified)
-/

public section

open Set

namespace WantedExt.Physics

/-! ## A. The theorem -/

/-- **Riemann invariants of an isentropic gas.** Let `Ω` be an open set in the `(x, t)`
plane. The velocity `u` and density `ρ` are C¹ on `Ω`, and `ρ` takes values in an open
interval `I` of positive reals. The pressure `p` at fixed entropy is C¹ on `I` with `p' > 0`
there. Assume the Euler equations `ρₜ + (ρu)ₓ = 0` and `uₜ + u uₓ = −(p(ρ))ₓ / ρ` throughout
`Ω`, with no viscosity, heat transfer or body force.

Fix a reference density `ρ₀ ∈ I` and a sign `σ = 1` or `σ = −1`. Write `c(r) = √(p'(r))`
for the sound speed and `Q(r)` for the oriented integral of `c(s) / s` from `ρ₀` to `r`.
Let `X` be C¹ on a time interval `T`. For every `t ∈ T`, suppose `(X(t), t) ∈ Ω` and the
derivative of `X` within `T` is `u + σ c(ρ)` evaluated at `(X(t), t)`. Then the invariant
`J = u + σ Q(ρ)` satisfies `J(X(a), a) = J(X(b), b)` for every `a, b ∈ T`.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover, 1945, Art. 282, (1)–(8),
p. 482)][lamb1945hydrodynamics] (not read; unverified).

Source: [D. Tong, *Fluid Mechanics* (Cambridge lecture notes, 10 June 2026, §§4.5–4.5.1,
(4.78)–(4.85) and discussion after (4.85), pp. 158–161)][tong2026fluids] (not read; unverified). -/
theorem riemannInvariant_eq_of_isentropicEuler
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (u ρ : ℝ × ℝ → ℝ)
    (hu : ContDiffOn ℝ 1 u Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hpos : I ⊆ Ioi 0)
    (hρI : MapsTo ρ Ω I) (p : ℝ → ℝ) (hp : ContDiffOn ℝ 1 p I)
    (hp' : ∀ r ∈ I, 0 < deriv p r)
    (hmass : ∀ x t : ℝ, (x, t) ∈ Ω →
      deriv (fun τ ↦ ρ (x, τ)) t + deriv (fun y ↦ ρ (y, t) * u (y, t)) x = 0)
    (hmom : ∀ x t : ℝ, (x, t) ∈ Ω →
      deriv (fun τ ↦ u (x, τ)) t + u (x, t) * deriv (fun y ↦ u (y, t)) x =
        -(deriv (fun y ↦ p (ρ (y, t))) x) / ρ (x, t))
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ I) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (T : Set ℝ) (hT : T.OrdConnected) (X : ℝ → ℝ) (hX : ContDiffOn ℝ 1 X T)
    (hpath : MapsTo (fun t ↦ (X t, t)) T Ω) :
    let c (r : ℝ) := Real.sqrt (deriv p r)
    let Q (r : ℝ) := ∫ s in ρ₀..r, c s / s
    let J (z : ℝ × ℝ) := u z + σ * Q (ρ z)
    (∀ t ∈ T, HasDerivWithinAt X (u (X t, t) + σ * c (ρ (X t, t))) T t) →
      ∀ a ∈ T, ∀ b ∈ T, J (X a, a) = J (X b, b) := by
  have _ := hX
  intro c Q J hX' a ha b hb
  have hcpos (r : ℝ) (hr : r ∈ I) : 0 < c r := Real.sqrt_pos.2 (hp' r hr)
  have hcsq (r : ℝ) (hr : r ∈ I) : c r * c r = deriv p r := Real.mul_self_sqrt (hp' r hr).le
  have hdp : ContinuousOn (deriv p) I := hp.continuousOn_deriv_of_isOpen hI le_rfl
  have hcQ : ContinuousOn (fun s => c s / s) I :=
    (hdp.sqrt).div continuousOn_id fun s hs => (hpos hs).ne'
  -- the derivative of `Q`
  have hQ (r : ℝ) (hr : r ∈ I) : HasDerivAt Q (c r / r) r := by
    have hsub : uIcc ρ₀ r ⊆ I := hInt.uIcc_subset hρ₀ hr
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcQ.mono hsub).intervalIntegrable)
      (hcQ.stronglyMeasurableAtFilter hI r hr) ((hcQ r hr).continuousAt (hI.mem_nhds hr))
  -- the derivative of the invariant along the path
  have hder (t : ℝ) (ht : t ∈ T) : HasDerivWithinAt (fun t => J (X t, t)) 0 T t := by
    have hz : (X t, t) ∈ Ω := hpath ht
    have hnhds := hΩ.mem_nhds hz
    have hr := hρI hz
    have hr0 : ρ (X t, t) ≠ 0 := (hpos hr).ne'
    have hdu := ((hu.differentiableOn one_ne_zero _ hz).differentiableAt hnhds).hasFDerivAt
    have hdρ := ((hρ.differentiableOn one_ne_zero _ hz).differentiableAt hnhds).hasFDerivAt
    -- slices
    have hline1 : HasDerivAt (fun y : ℝ => (y, t)) (1, 0) (X t) :=
      HasDerivAt.prodMk (hasDerivAt_id (X t)) (hasDerivAt_const (X t) t)
    have hline2 : HasDerivAt (fun τ : ℝ => (X t, τ)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t (X t)) (hasDerivAt_id t)
    have ux : HasDerivAt (fun y => u (y, t)) (fderiv ℝ u (X t, t) (1, 0)) (X t) :=
      hdu.comp_hasDerivAt (X t) hline1
    have ut : HasDerivAt (fun τ => u (X t, τ)) (fderiv ℝ u (X t, t) (0, 1)) t :=
      hdu.comp_hasDerivAt t hline2
    have rx : HasDerivAt (fun y => ρ (y, t)) (fderiv ℝ ρ (X t, t) (1, 0)) (X t) :=
      hdρ.comp_hasDerivAt (X t) hline1
    have rt : HasDerivAt (fun τ => ρ (X t, τ)) (fderiv ℝ ρ (X t, t) (0, 1)) t :=
      hdρ.comp_hasDerivAt t hline2
    have hpd : HasDerivAt p (deriv p (ρ (X t, t))) (ρ (X t, t)) :=
      ((hp.differentiableOn one_ne_zero _ hr).differentiableAt (hI.mem_nhds hr)).hasDerivAt
    have px : HasDerivAt (fun y => p (ρ (y, t)))
        (deriv p (ρ (X t, t)) * fderiv ℝ ρ (X t, t) (1, 0)) (X t) :=
      HasDerivAt.comp (X t) (h := fun y => ρ (y, t)) hpd rx
    have e1 := hmass (X t) t hz
    have e2 := hmom (X t) t hz
    rw [rt.deriv, (rx.fun_mul ux).deriv] at e1
    rw [ut.deriv, ux.deriv, px.deriv, ← hcsq _ hr] at e2
    -- along the path
    have hpathd : HasDerivWithinAt (fun t => (X t, t))
        (u (X t, t) + σ * c (ρ (X t, t)), 1) T t :=
      HasDerivWithinAt.prodMk (hX' t ht) (hasDerivWithinAt_id t T)
    have hv (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ) : L (w, 1) = w * L (1, 0) + L (0, 1) := by
      have : ((w, 1) : ℝ × ℝ) = w • (1, 0) + (0, 1) := by simp
      rw [this, map_add, map_smul, smul_eq_mul]
    have hJu : HasDerivWithinAt (fun t => u (X t, t)) _ T t :=
      hdu.comp_hasDerivWithinAt (f := fun t => (X t, t)) t hpathd
    have hJρ : HasDerivWithinAt (fun t => ρ (X t, t)) _ T t :=
      hdρ.comp_hasDerivWithinAt (f := fun t => (X t, t)) t hpathd
    have hJQ := HasDerivAt.comp_hasDerivWithinAt t (h := fun t => ρ (X t, t)) (hQ _ hr) hJρ
    refine (hJu.add (hJQ.const_mul σ)).congr_deriv ?_
    rw [hv (fderiv ℝ u (X t, t)), hv (fderiv ℝ ρ (X t, t))]
    set C := c (ρ (X t, t))
    set R := ρ (X t, t)
    set V := u (X t, t)
    set Ux := fderiv ℝ u (X t, t) (1, 0)
    set Ut := fderiv ℝ u (X t, t) (0, 1)
    set Rx := fderiv ℝ ρ (X t, t) (1, 0)
    set Rt := fderiv ℝ ρ (X t, t) (0, 1)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hUt : Ut = -(C * C * Rx) / R - V * Ux := by linarith
    have hRt : Rt = -(Rx * V + R * Ux) := by linarith
    rw [hUt, hRt]
    field_simp
    linear_combination C ^ 2 * Rx * hσ2
  -- a function with derivative zero on an interval is constant
  have hmono (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
      J (X a, a) = J (X b, b) := by
    have hsub : Icc a b ⊆ T := hT.out ha hb
    refine (constant_of_has_deriv_right_zero (f := fun t => J (X t, t))
      (fun t ht => ((hder t (hsub ht)).continuousWithinAt).mono hsub) (fun t ht => ?_) b
      ⟨hab, le_rfl⟩).symm
    refine ((hder t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin ?_)
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun s hs => hsub ⟨ht.1.trans hs.1, hs.2⟩
  rcases le_total a b with h | h
  · exact hmono a b ha hb h
  · exact (hmono b a hb ha h).symm

end WantedExt.Physics
