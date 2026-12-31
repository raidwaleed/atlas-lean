/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith
import Physlib.Mathematics.Modules.CrossProduct

/-!
# Projection deficit and the torque Jacobian

A cluster's projection deficit is the squared Euclidean norm of its transpose torque response.

## i. Overview

The gimbal and spin axes describe a fixed configuration. Their ordered cross product is
mapped to a torque column by multiplying by the common rotor momentum magnitude. We use
the ordinary dot product on three coordinates and the Euclidean norm on the output.

## ii. Key results

* `RotorCluster.deficit_eq_norm_sq` gives the identity for any count and real scale.
* `RotorCluster.deficit_eq_norm_sq_of_cluster` gives the single-gimbal cluster statement.

## iii. Table of contents

* A. Fixed rotor geometry
* B. Projection deficit of the cluster

## iv. References

The identity is derived here with the torque-axis convention of the ATLAS page
*Single-gimbal control moment gyroscope dynamics and torque Jacobian*.
-/

open scoped Matrix

namespace RotorCluster

local notation "V" => (Fin 3 → ℝ)

/-! ## A. Fixed rotor geometry -/

/-- For unit direction $u$ and unit gimbal axis $g$, the length of the projection of
$u$ onto the spin plane perpendicular to $g$. -/
@[expose] public noncomputable def projection (u g : V) : ℝ :=
  Real.sqrt (1 - (u ⬝ᵥ g) ^ 2)

/-- The torque Jacobian for fixed gimbal axes `g` and spin axes `h` at common scale `a`.
Its column $i$ is $a(g_i\times h_i)$. -/
@[expose] public noncomputable def jac {m : ℕ} (a : ℝ) (g h : Fin m → V) :
    Matrix (Fin 3) (Fin m) ℝ :=
  Matrix.of fun j i => a * (g i ⨯₃ h i) j

-- Evaluate the squared norm of u × (g × h) in two ways, without dividing by a projection.
private lemma frame_resolution {u g h : V} (hu : u ⬝ᵥ u = 1) (hg : g ⬝ᵥ g = 1)
    (hh : h ⬝ᵥ h = 1) (hgh : g ⬝ᵥ h = 0) :
    1 - (u ⬝ᵥ g) ^ 2 = (u ⬝ᵥ h) ^ 2 + (u ⬝ᵥ (g ⨯₃ h)) ^ 2 := by
  have ht : (g ⨯₃ h) ⬝ᵥ (g ⨯₃ h) = 1 := by
    rw [cross_dot_cross, hg, hh, hgh, zero_mul, mul_one, sub_zero]
  have hgrot : (g ⨯₃ h) ⨯₃ g = h := by
    rw [cross_cross_eq_smul_sub_smul, hg, dotProduct_comm h g, hgh, one_smul, zero_smul, sub_zero]
  have hhrot : (g ⨯₃ h) ⨯₃ h = -g := by
    rw [cross_cross_eq_smul_sub_smul, hgh, hh, zero_smul, one_smul, zero_sub]
  have H := Matrix.dotProduct_cross_cross_self (g ⨯₃ h) u
  rw [cross_dot_cross, hu, ht, dotProduct_comm (g ⨯₃ h) u,
    cross_cross_eq_smul_sub_smul' u g h, map_sub, map_smul, map_smul, hgrot, hhrot,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_neg, dotProduct_comm g u,
    smul_eq_mul, smul_eq_mul] at H
  linarith only [H]

/-! ## B. Projection deficit of the cluster -/

/-- For any finite collection of perpendicular unit pairs $g_i,h_i$, unit direction $u$,
and real scale $a$, the scaled sum of the squared projection deficits equals both
$a^2\sum_i (u^\top(g_i\times h_i))^2$ and $\|C^\top u\|_2^2$, where $C$ has columns
$a(g_i\times h_i)$. -/
public lemma deficit_eq_norm_sq {m : ℕ} (a : ℝ) (g h : Fin m → V) (u : V) (hu : u ⬝ᵥ u = 1)
    (haxes : ∀ i, g i ⬝ᵥ g i = 1 ∧ h i ⬝ᵥ h i = 1 ∧ g i ⬝ᵥ h i = 0) :
    let d := a ^ 2 * ∑ i, (projection u (g i) ^ 2 - (u ⬝ᵥ h i) ^ 2)
    d = a ^ 2 * ∑ i, (u ⬝ᵥ (g i ⨯₃ h i)) ^ 2 ∧
    d = ‖WithLp.toLp 2 ((jac a g h)ᵀ *ᵥ u)‖ ^ 2 := by
  intro d
  have hd : d = a ^ 2 * ∑ i, (u ⬝ᵥ (g i ⨯₃ h i)) ^ 2 := by
    apply congrArg (a ^ 2 * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hg, hh, hgh⟩ := haxes i
    rw [projection, frame_resolution hu hg hh hgh, Real.sq_sqrt (by positivity),
      add_sub_cancel_left]
  refine ⟨hd, hd.trans ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]
  change _ = ((a • (g i ⨯₃ h i)) ⬝ᵥ u) ^ 2
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm _ u, mul_pow]

/-- **Projection deficit and the torque Jacobian.** Fix the angles of $m\ge 3$ single-gimbal
control moment gyroscopes with common rotor momentum magnitude $a>0$. Let $g_i,h_i$ be
perpendicular unit gimbal and spin axes, $t_i=g_i\times h_i$ the torque axes, and $C$ the
matrix with columns $a t_i$. For every unit $u$, with $p_i=\sqrt{1-(u^\top g_i)^2}$,
the deficit $a^2\sum_i(p_i^2-(u^\top h_i)^2)$ equals $a^2\sum_i(u^\top t_i)^2$ and
$\|C^\top u\|_2^2$. The rotor count bound and the positivity of the magnitude are part of
the physical setting but are not needed for this identity, which is derived here. -/
public lemma deficit_eq_norm_sq_of_cluster {m : ℕ} (a : ℝ) (g h : Fin m → V) (u : V)
    (_hm : 3 ≤ m) (_ha : 0 < a) (hu : u ⬝ᵥ u = 1)
    (haxes : ∀ i, g i ⬝ᵥ g i = 1 ∧ h i ⬝ᵥ h i = 1 ∧ g i ⬝ᵥ h i = 0) :
    let d := a ^ 2 * ∑ i, (projection u (g i) ^ 2 - (u ⬝ᵥ h i) ^ 2)
    d = a ^ 2 * ∑ i, (u ⬝ᵥ (g i ⨯₃ h i)) ^ 2 ∧
    d = ‖WithLp.toLp 2 ((jac a g h)ᵀ *ᵥ u)‖ ^ 2 :=
  deficit_eq_norm_sq a g h u hu haxes

end RotorCluster
