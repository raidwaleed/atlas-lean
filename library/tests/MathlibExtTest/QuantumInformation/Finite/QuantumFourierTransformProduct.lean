/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.QuantumFourierTransformProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Tests: product form of the quantum Fourier transform on a basis state

The two entries of the transform of the basis state `1` on one qubit.
-/

open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open WantedExt.QuantumInformation.QuantumFourierTransformProductWanted

/-- On one qubit the transform of the basis state `1` has the entry `1 / √2` at `0`. -/
example : Matrix.mulVec (qftMatrix (2 ^ 1)) (Pi.single 1 (1 : ℂ)) 0 =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [qftMatrix_mulVec_basis_eq_prod 1 one_pos 1]
  simp

/-- On one qubit the transform of the basis state `1` has the entry `-1 / √2` at `1`. -/
example : Matrix.mulVec (qftMatrix (2 ^ 1)) (Pi.single 1 (1 : ℂ)) 1 =
    -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [qftMatrix_mulVec_basis_eq_prod 1 one_pos 1]
  have h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2⁻¹) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 2⁻¹ = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  simp [h]
