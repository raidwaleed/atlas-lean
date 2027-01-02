/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ReflectionMultiplicity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for reflection of individual roots -/

open MathlibExt Polynomial
open scoped ComplexConjugate

-- A double root at 2 reflects to a double root at 1/2.
example :
    let p : ℂ[X] := C 4 * X ^ 4 - C 20 * X ^ 3 + C 33 * X ^ 2 - C 20 * X ^ 1 + C 4
    p.rootMultiplicity 2 = 2 ∧ p.rootMultiplicity (1 / 2) = 2 := by
  intro p
  have hd : p.natDegree = 4 := by unfold p; compute_degree!
  have hn : 1 ≤ p.natDegree := by rw [hd]; decide
  have hs (k : ℕ) (hk : k ≤ p.natDegree) :
      p.coeff (p.natDegree - k) = 1 * conj (p.coeff k) := by
    rw [hd] at hk ⊢
    interval_cases k <;> norm_num [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_C, map_ofNat (starRingEnd ℂ)]
  have hf : p = (X - C 2) ^ 2 * (C 2 * X - 1) ^ 2 := by
    simp only [p, map_ofNat]
    ring
  have h2 : p.rootMultiplicity 2 = 2 := by
    have hp := ne_zero_of_natDegree_gt hn
    have hnr : ¬IsRoot ((C 2 * X - 1 : ℂ[X]) ^ 2) 2 := by norm_num [IsRoot]
    rw [hf, rootMultiplicity_mul (hf.symm.trans_ne hp), rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hnr, add_zero]
  have h := (reflected_rootMultiplicity_eq p 1 hn (by simp) hs).2.2.1 2 (by norm_num)
  exact ⟨h2, by simpa [map_ofNat] using h.symm.trans h2⟩

-- A nonreal unit-circle root tests both conjugation and the phase of the factorization.
example : (X - C Complex.I).IsRoot Complex.I ∧ 1 / conj Complex.I = Complex.I ∧
    X - C Complex.I = C (-Complex.I) * (1 - C (conj Complex.I) * X) := by
  have h := reflected_rootMultiplicity_eq (X - C Complex.I) (-Complex.I)
    (by simp) (by simp) (by
      rw [natDegree_X_sub_C]
      intro k hk
      interval_cases k <;> simp [coeff_X, coeff_C, Complex.I_sq, ← sq])
  refine ⟨by simp [IsRoot], h.2.2.2 _ Complex.norm_I, ?_⟩
  simpa using h.1
