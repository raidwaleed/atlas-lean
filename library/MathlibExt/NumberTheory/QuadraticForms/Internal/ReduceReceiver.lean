/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkTransport
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearDenominator
public import MathlibExt.NumberTheory.QuadraticForms.Internal.BoundedTriple
import Mathlib.Tactic.Ring

/-!
# Reducing the receiving lattice

Reduction must preserve both a congruence transported from the original lattice and any
common divisor requested of the representing vector.
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal.Extension

variable {A : Extension} {m : ℕ} {w l : ℤ} {B : Matrix (Fin 3) (Fin 3) ℤ}

/- A unimodular change of basis preserves the transported data. -/
public theorem carries.pull (h : A.carries m w l B) (U : Matrix (Fin 3) (Fin 3) ℤ)
    (hu : U.det ^ 2 = 1) : A.carries m w l (Uᵀ * B * U) := by
  obtain ⟨hp, he, hd, y, ht, hn, hl⟩ := h
  have hne : U.det ≠ 0 := fun h0 => by simp [h0] at hu
  have hR : U.adjugateᵀ * (Uᵀ * B * U) * U.adjugate = (1 : ℤ) ^ 2 • B := by
    calc
      _ = (U * U.adjugate)ᵀ * B * (U * U.adjugate) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [mul_adjugate, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, hu, one_pow]
  obtain ⟨hmark, hval⟩ := ht.step (r := 1) (z := U.adjugate *ᵥ y) zero_lt_one
    ⟨1, 0, by ring⟩ hR (by simp)
  refine ⟨pull_pos hp U hne, even_diagonal hp.isHermitian.isSymm he U, ?_, _, hmark,
    hval.trans hn, ?_⟩
  · rw [det_mul, det_mul, det_transpose, mul_right_comm, ← sq, hu, one_mul, hd]
  · intro i
    change l ∣ ∑ j, U.adjugate i j * y j
    exact Finset.dvd_sum fun j _ => (hl j).mul_left (U.adjugate i j)

/- The receiving lattice can be chosen within the bounded search region. -/
public theorem carries.reduce (h : A.carries m w l B) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℤ, A.carries m w l C ∧ BoundedTriple C :=
  exists_boundedTriple (A.carries m w l) ⟨B, h⟩ (fun _ hb => hb.1) (fun _ hb => hb.pull)

end NumberTheory.QuadraticForms.Internal.Extension
