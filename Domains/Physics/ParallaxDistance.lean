/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Distance from a symmetric parallax baseline

This module proves `parallax_distance`: for two observers $A, B \in \mathbb{R}^3$ separated by a
symmetric baseline $\operatorname{dist}(A, B) = 2b > 0$ viewing a stationary source $S$ on the
perpendicular bisector ($\operatorname{dist}(S, A) = \operatorname{dist}(S, B)$) at distance
$d > 0$ from the midpoint $M = \operatorname{midpoint}_{\mathbb{R}}(A, B)$, the parallax half-angle
$p = \angle A S B / 2$ satisfies $0 < p < \pi / 2$, $p = \arctan(b / d)$, and $d = b / \tan p$.
-/

namespace WantedExt.Physics

open Real EuclideanGeometry
open scoped RealInnerProductSpace

/-- Two observers at `A` and `B` in Euclidean space, with baseline length `dist A B = 2 * b`,
`b > 0`, see the same stationary point source `S` in the perpendicular-bisector geometry:
`dist S A = dist S B`, at distance `d > 0` from the midpoint `midpoint ℝ A B` of the baseline. The
parallax angle `p` is half the angle between the two lines of sight, `p = ∠ A S B / 2`, in
radians. Then `0 < p < π / 2`, `p = arctan (b / d)` and `d = b / tan p`. The full angular
displacement is `∠ A S B = 2 * p`, not `p`.

The baseline and the distance are in the same unit: with the baseline in astronomical units the
formula returns a distance in astronomical units. This is a Euclidean model with a stationary
source and a known baseline, not an estimator for noisy fitted parallaxes, and `tan p` is not
replaced by `p`.

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
§19.2. -/
public theorem parallax_distance {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (A B S : EuclideanSpace ℝ (Fin 3)) (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = arctan (b / d) ∧ d = b / tan p := by
  intro p
  set M := midpoint ℝ A B
  set u := M - S
  set v := A - M
  have hv_B : M - B = v := by
    simp only [v, M, midpoint_eq_smul_add, invOf_eq_inv]
    ext i
    simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hAS_vec : A - S = u + v := by dsimp only [u, v]; abel
  have hBS_vec : B - S = u - v := by
    have : B - S = (M - S) - (M - B) := by abel
    rw [this, hv_B]
  have hAB_vec : A - B = (2 : ℝ) • v := by
    have : A - B = (A - M) + (M - B) := by abel
    rw [this, hv_B, two_smul]
  have hu_norm : ‖u‖ = d := by
    rw [← dist_eq_norm, dist_comm]
    exact hSM
  have hv_norm : ‖v‖ = b := by
    have h1 : ‖A - B‖ = 2 * b := by rwa [← dist_eq_norm]
    rw [hAB_vec, norm_smul, Real.norm_ofNat] at h1
    linarith
  have horth : ⟪u, v⟫ = 0 := by
    have h1 : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      have hdist : ‖A - S‖ = ‖B - S‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm A S, dist_comm B S]
        exact hS
      rw [hAS_vec, hBS_vec] at hdist
      rw [hdist]
    rw [norm_add_sq_real u v, norm_sub_sq_real u v] at h1
    linarith
  have hAS_sq : ‖A - S‖ ^ 2 = d ^ 2 + b ^ 2 := by
    rw [hAS_vec, norm_add_sq_real, horth, hu_norm, hv_norm]
    ring
  have hBS_sq : ‖B - S‖ ^ 2 = d ^ 2 + b ^ 2 := by
    rw [hBS_vec, norm_sub_sq_real, horth, hu_norm, hv_norm]
    ring
  have hprod_norm : ‖A - S‖ * ‖B - S‖ = d ^ 2 + b ^ 2 := by
    have h1 : ‖A - S‖ = √(d ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (A - S)), hAS_sq]
    have h2 : ‖B - S‖ = √(d ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (B - S)), hBS_sq]
    rw [h1, h2, Real.mul_self_sqrt (by positivity)]
  have hinner : ⟪A - S, B - S⟫ = d ^ 2 - b ^ 2 := by
    rw [hAS_vec, hBS_vec, inner_add_left u v (u - v), inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, real_inner_comm v u,
      hu_norm, hv_norm]
    ring
  set θ := arctan (b / d)
  have hθ_pos : 0 < θ := arctan_pos.mpr (div_pos hb hd)
  have hθ_lt : θ < π / 2 := arctan_lt_pi_div_two (b / d)
  have hcos2 : cos (2 * θ) = (d ^ 2 - b ^ 2) / (d ^ 2 + b ^ 2) := by
    rw [cos_two_mul, cos_sq_arctan]
    have hden : d ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [hd.ne', hden]
    ring
  have hang : ∠ A S B = 2 * θ := by
    rw [angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, hinner, hprod_norm, ← hcos2,
      arccos_cos (by linarith) (by linarith)]
  have hp_eq : p = θ := by
    dsimp only [p]
    rw [hang]
    ring
  have htan : tan p = b / d := by
    rw [hp_eq, tan_arctan]
  refine ⟨hp_eq ▸ hθ_pos, hp_eq ▸ hθ_lt, hp_eq, ?_⟩
  rw [htan]
  field_simp [hb.ne', hd.ne']

end WantedExt.Physics
