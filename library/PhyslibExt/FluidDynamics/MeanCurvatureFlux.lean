/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.IrrotationalWaterWaves
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized slope in the water-wave curvature operator

The derivative of the capillary flux is symmetric and uniformly elliptic on bounded slopes.

## i. Overview

We use the sign convention in `FluidDynamics.IrrotationalWaterWaves.capillaryDivergence`.
The horizontal gradient has Euclidean length, not the maximum of its coordinate magnitudes.

## ii. Key results

* `MeanCurvatureFlux.capillaryDivergence_eq`: the divergence of the normalized gradient.
* `MeanCurvatureFlux.slope_derivative_and_bounds`: the derivative and its quadratic form.

## iii. Table of contents

* A. The surface flux
* B. Differentiation and ellipticity

## iv. References

The flux convention is that of the ATLAS page *Mean curvature of a water-wave surface*
(reference not read; unverified). The derivative and bounds are derived here.

## A. The surface flux
-/

@[expose] public section

open scoped InnerProductSpace
open FluidDynamics.IrrotationalWaterWaves MetaMathlibExt

namespace MeanCurvatureFlux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The slope factor $w(p)=\sqrt{1+\|p\|^2}$ for a vector in a normed additive group. -/
noncomputable def w (p : V) : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)

/-- The normalized slope $F(p)=p/\sqrt{1+\|p\|^2}$ in a real inner product space. -/
noncomputable def F (p : V) : V := (w p)⁻¹ • p

/-- For any elevation $\eta$, the capillary divergence is the sum of the horizontal
partial derivatives of the corresponding components of $F(\nabla\eta)$. Both sides use
`partialDeriv`, which gives zero for an undefined coordinate derivative. -/
lemma capillaryDivergence_eq {d : ℕ} (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    capillaryDivergence η x =
      ∑ i, partialDeriv (fun z => F (WithLp.toLp 2 (horizontalGradient η z)) i) i x := by
  have hnorm (v : Fin d → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  simp only [capillaryDivergence, F, w, PiLp.smul_apply, smul_eq_mul, hnorm, div_eq_inv_mul]

/-! ## B. Differentiation and ellipticity -/

private lemma derivative (p : V) :
    HasFDerivAt F (fderiv ℝ F p) p ∧
      ∀ h, fderiv ℝ F p h = (w p)⁻¹ • h - (⟪p, h⟫_ℝ / w p ^ 3) • p := by
  have hp : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hw : 0 < w p := Real.sqrt_pos.mpr hp
  have hs := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add 1).sqrt hp.ne'
  have hi := (hasDerivAt_inv hw.ne').comp_hasFDerivAt p hs
  have hd := hi.fun_smul (hasFDerivAt_id (𝕜 := ℝ) p)
  change HasFDerivAt F _ p at hd
  refine ⟨hd.differentiableAt.hasFDerivAt, ?_⟩
  intro h
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, id_eq, two_smul,
    smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  unfold w at hw ⊢
  field_simp
  ring

private lemma slope_estimates (p : V) :
    let A := fderiv ℝ F p
    HasFDerivAt F A p ∧
      (∀ h, A h = (w p)⁻¹ • h - (⟪p, h⟫_ℝ / w p ^ 3) • p) ∧
      (∀ h k, ⟪k, A h⟫_ℝ = ⟪h, A k⟫_ℝ) ∧
      ∀ x, ⟪x, A x⟫_ℝ = ((1 + ‖p‖ ^ 2) * ‖x‖ ^ 2 - ⟪p, x⟫_ℝ ^ 2) / w p ^ 3 ∧
        ‖x‖ ^ 2 / w p ^ 3 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ ‖x‖ ^ 2 / w p ∧
        ∀ M : ℝ, 0 ≤ M → ‖p‖ ≤ M →
          (1 + M ^ 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  intro A
  obtain ⟨hd, ha⟩ := derivative p
  refine ⟨hd, ha, ?_, ?_⟩
  · intro h k
    rw [ha h, ha k, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm h k, real_inner_comm p k, real_inner_comm p h]
    ring
  intro x
  have hw : 1 ≤ w p := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw0 := zero_lt_one.trans_le hw
  have hw2 : w p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hq : ⟪x, A x⟫_ℝ = ‖x‖ ^ 2 / w p - ⟪p, x⟫_ℝ ^ 2 / w p ^ 3 := by
    rw [ha, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm p x]
    ring
  have he : ⟪x, A x⟫_ℝ = ((1 + ‖p‖ ^ 2) * ‖x‖ ^ 2 - ⟪p, x⟫_ℝ ^ 2) / w p ^ 3 := by
    rw [hq, ← hw2]
    field_simp
  have hlo : ‖x‖ ^ 2 / w p ^ 3 ≤ ⟪x, A x⟫_ℝ := by
    have hcs : ⟪p, x⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow, sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg p) (norm_nonneg x))]
      exact abs_real_inner_le_norm p x
    rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hcs]
  have hhi : ⟪x, A x⟫_ℝ ≤ ‖x‖ ^ 2 / w p := hq.trans_le (sub_le_self _ (by positivity))
  refine ⟨he, hlo, hhi, fun M hM hp => ⟨?_, hhi.trans (div_le_self (sq_nonneg _) hw)⟩⟩
  have hm : w p ≤ Real.sqrt (1 + M ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add_right ((sq_le_sq₀ (norm_nonneg p) hM).mpr hp) 1)
  have hc : (1 + M ^ 2) ^ (-(3 / 2 : ℝ)) = ((Real.sqrt (1 + M ^ 2)) ^ 3)⁻¹ := by
    have h : 0 ≤ 1 + M ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h, Real.rpow_neg h]
    norm_num
  rw [hc, ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hw0 3)
    (pow_le_pow_left₀ hw0.le hm 3)).trans hlo

/-- In Euclidean dimension $d\ge 1$, the flux $F(p)=p/w(p)$ with $w(p)=\sqrt{1+|p|^2}$
is Fréchet differentiable at every slope, including zero. Its derivative $A=DF(p)$ is
symmetric and satisfies $Ah=h/w(p)-p(p\cdot h)/w(p)^3$. For every $x$,
$$
\frac{|x|^2}{w(p)^3}\le x\cdot Ax
=\frac{(1+|p|^2)|x|^2-(p\cdot x)^2}{w(p)^3}\le\frac{|x|^2}{w(p)}.
$$
For every $M\ge 0$ the bounds $(1+M^2)^{-3/2}|x|^2\le x\cdot Ax\le |x|^2$ hold uniformly
for $|p|\le M$. The dimension condition `_hd` records the surface model; the estimates
also hold in dimension zero.

The formulas and estimates are derived here. The flux convention follows *Mean curvature
of a water-wave surface* (reference not read; unverified). -/
lemma slope_derivative_and_bounds {d : ℕ} (_hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d)) :
    let A := fderiv ℝ F p
    HasFDerivAt F A p ∧
      (∀ h, A h = (w p)⁻¹ • h - (⟪p, h⟫_ℝ / w p ^ 3) • p) ∧
      (∀ h k, ⟪k, A h⟫_ℝ = ⟪h, A k⟫_ℝ) ∧
      ∀ x, ⟪x, A x⟫_ℝ = ((1 + ‖p‖ ^ 2) * ‖x‖ ^ 2 - ⟪p, x⟫_ℝ ^ 2) / w p ^ 3 ∧
        ‖x‖ ^ 2 / w p ^ 3 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ ‖x‖ ^ 2 / w p ∧
        ∀ M : ℝ, 0 ≤ M → ‖p‖ ≤ M →
          (1 + M ^ 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ ‖x‖ ^ 2 :=
  slope_estimates p

end MeanCurvatureFlux
