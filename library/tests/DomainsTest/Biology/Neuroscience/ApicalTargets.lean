/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ApicalTargets
import Mathlib.Tactic.NormNum

/-!
**A one-neuron logistic network.** Both weight matrices are the identity, the gain and
rate scale are one, and the bias is zero. At hidden input zero the output is $1/2$.
The target $1$ produces a nonzero error; we check both its Gram eigenvalue and its loss
at this particular step, without assuming the target lies within an unspecified radius.
-/

namespace DomainsTest.Biology.Neuroscience.ApicalTargets

open Domains.Biology.Neuroscience.ApicalTargets Matrix Real WithLp
open scoped Matrix

private abbrev Vec := EuclideanSpace ℝ Unit

private noncomputable abbrev net : Vec → Vec := sigmoidLayer sigmoid 1 1 (1 : Matrix Unit Unit ℝ) 0

private noncomputable abbrev jac : Vec → Matrix Unit Unit ℝ :=
  layerJacobian sigmoid 1 1 (1 : Matrix Unit Unit ℝ) 0

private noncomputable abbrev target : Vec := toLp 2 fun _ ↦ 1

private noncomputable abbrev residualSlope := 1 - 1 / 4 * (sigmoid (1 / 2) * (1 - sigmoid (1 / 2)))

private theorem net_apply (x : Vec) : net x () = sigmoid (x ()) := by simp [net, sigmoidLayer]

private theorem gram_eigenvalue : IsGreatest (spectrum ℝ
    ((1 - jac 0 * jac (net 0))ᵀ * (1 - jac 0 * jac (net 0)))) (residualSlope ^ 2) := by
  have heq : (1 - jac 0 * jac (net 0))ᵀ * (1 - jac 0 * jac (net 0)) =
      algebraMap ℝ (Matrix Unit Unit ℝ) (residualSlope ^ 2) := by
    ext i j
    cases i
    cases j
    simp [residualSlope, jac, layerJacobian, net, sigmoidLayer, deriv_sigmoid,
      Matrix.mul_apply, Matrix.algebraMap_eq_diagonal]
    ring
  rw [heq, spectrum.scalar_eq]
  exact isGreatest_singleton

private theorem mu_lt_one : residualSlope ^ 2 < 1 := by
  have hs := sigmoid_pos (1 / 2)
  have ht := sigmoid_lt_one (1 / 2)
  have hp := mul_pos hs (sub_pos.mpr ht)
  have hu := mul_le_mul_of_nonneg_left (by linarith : 1 - sigmoid (1 / 2) ≤ 1) hs.le
  unfold residualSlope
  apply (sq_lt_one_iff_abs_lt_one _).mpr
  rw [abs_lt]
  constructor <;> linarith

private theorem local_step : ∃ δ > 0, ∀ y, ‖y - net 0‖ < δ →
    ‖y - net (0 + net y - net (net 0))‖ ^ 2 ≤ ‖y - net 0‖ ^ 2 ∧
      (y - net 0 ≠ 0 → ‖y - net (0 + net y - net (net 0))‖ ^ 2 < ‖y - net 0‖ ^ 2) :=
  sigmoid_output_loss (fun x ↦ (hasDerivAt_sigmoid x).differentiableAt) 1 1 1 1 0 0
    gram_eigenvalue mu_lt_one

private theorem target_one_test : target - net 0 ≠ 0 ∧
    ‖target - net (0 + net target - net (net 0))‖ ^ 2 < ‖target - net 0‖ ^ 2 := by
  have h0 : net 0 () = 1 / 2 := by simp [net_apply, one_div]
  have hx : target () = 1 := rfl
  have hhidden : 0 < net target () - net (net 0) () := by
    rw [sub_pos, net_apply (net 0), net_apply target, sigmoid_lt_iff, h0, hx]
    norm_num
  have ho : 1 / 2 < sigmoid (net target () - net (net 0) ()) := by
    simpa [one_div] using sigmoid_strictMono hhidden
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hy := congrArg (fun z : Vec ↦ z ()) (sub_eq_zero.mp h)
    norm_num [h0, hx] at hy
  · simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs,
      zero_add, PiLp.sub_apply]
    change (target () - net (net target - net (net 0)) ()) ^ 2 < (target () - net 0 ()) ^ 2
    rw [net_apply, PiLp.sub_apply, hx, h0]
    nlinarith [sigmoid_lt_one (net target () - net (net 0) ()), sq_nonneg
      (sigmoid (net target () - net (net 0) ()) - 1 / 2)]

private theorem bias_test : jac 0 () () = 1 / 4 ∧
    layerJacobian sigmoid 1 1 (1 : Matrix Unit Unit ℝ) (fun _ ↦ log 3) 0 () () = 3 / 16 := by
  have hs : sigmoid (log 3) = 3 / 4 := by
    rw [sigmoid_def, exp_neg, exp_log (by norm_num)]
    norm_num
  norm_num [jac, layerJacobian, deriv_sigmoid, hs]

end DomainsTest.Biology.Neuroscience.ApicalTargets
