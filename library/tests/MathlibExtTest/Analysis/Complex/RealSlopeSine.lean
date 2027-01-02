/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RealSlopeSine

/-! # Tests for the complex sine equation with real slope -/

open Complex MathlibExt

-- A zero of cosine is excluded even at slope zero, where the totalized tangent vanishes.
example (b : ℝ) (z : ℂ) (hz : cos z = 0) : sin z ≠ b * cos z :=
  fun h ↦ ((complex_sine_eq_real_mul_cosine b z).2 h).2 hz

-- Every real slope has solutions below the principal interval as well.
example (b : ℝ) :
    sin ((Real.arctan b : ℂ) - Real.pi) = b * cos ((Real.arctan b : ℂ) - Real.pi) := by
  apply (complex_sine_eq_real_mul_cosine b _).1.mpr
  exact ⟨-1, by simp [sub_eq_add_neg]⟩

-- No real slope can give a solution at the imaginary unit.
example (b : ℝ) : sin I ≠ b * cos I := by
  intro h
  simpa using ((complex_sine_eq_real_mul_cosine b I).2 h).1
