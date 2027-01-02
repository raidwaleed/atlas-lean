/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.DivisorCharacterSum
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Character bounds for a linear modulus and a nonreduced quotient -/

open Polynomial MetaMathlibExt

-- A linear modulus has no reciprocal roots. This includes the cutoff at degree zero.
example (χ : MulChar (AdjoinRoot (X : (ZMod 3)[X])) ℂ) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ᶠ f ∈ {f : (ZMod 3)[X] | f.Monic ∧ f.natDegree ≤ N},
      χ (AdjoinRoot.mk X f) * (monicDivisorCount 1 f : ℂ)‖ ≤ 1 := by
  simpa using! norm_sum_mulChar_divisorCount_le monic_X χ hχ (le_refl 1) N

-- The estimate for the repeated factor applies at every positive moment.
example {s j : ℕ} (χ : MulChar (AdjoinRoot ((X : (ZMod 2)[X]) ^ s)) ℂ)
    (hχ : χ ≠ 1) (hj : 0 < j) :
    ‖FiniteFieldLine.moment (PolynomialCharacter.residueWeight χ) j‖ ≤
      ((s - 1 : ℕ) : ℝ) * Real.sqrt 2 ^ j := by
  simpa [ZMod.card] using PolynomialCharacter.norm_moment_le (monic_X_pow _) χ hχ j hj

-- The unit 1 + X modulo X² is detected by a nonprincipal character, even over two elements.
example :
    ∃ χ : MulChar (AdjoinRoot ((X : (ZMod 2)[X]) ^ 2)) ℂ, χ ≠ 1 ∧ ∀ N : ℕ,
      ‖∑ᶠ f ∈ {f : (ZMod 2)[X] | f.Monic ∧ f.natDegree ≤ N},
        χ (AdjoinRoot.mk (X ^ 2) f) * (monicDivisorCount 2 f : ℂ)‖ ≤
        (Real.sqrt 2 + 1) ^ 2 := by
  classical
  let m := (X : (ZMod 2)[X]) ^ 2
  have hm : m.Monic := monic_X_pow _
  let := hm.finite_adjoinRoot
  let := Module.finite_of_finite (ZMod 2) (M := AdjoinRoot m)
  let t := AdjoinRoot.mk m X
  have ht : t ≠ 0 := AdjoinRoot.mk_ne_zero_of_natDegree_lt hm X_ne_zero (by simp [m])
  have hs : t ^ 2 = 0 := by unfold t; rw [← map_pow]; exact AdjoinRoot.mk_self
  have hu : IsUnit (1 + t) := isUnit_of_dvd_one ⟨1 - t, by rw [← sq_sub_sq, one_pow, hs, sub_zero]⟩
  obtain ⟨χ, hx⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (AdjoinRoot m) ℂ
    (a := 1 + t) (by simpa using ht)
  have hχ : χ ≠ 1 := fun h => hx (h ▸ MulChar.one_apply hu)
  refine ⟨χ, hχ, fun N => ?_⟩
  simpa [m, ZMod.card] using! norm_sum_mulChar_divisorCount_le hm χ hχ (h := 2) (by decide) N
