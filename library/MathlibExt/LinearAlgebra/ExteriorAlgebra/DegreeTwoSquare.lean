/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Tactic.Abel

import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity

/-!
# Squares of degree-two exterior elements

Over every commutative ring, degree-two exterior elements commute and their
squares are twice another exterior element. No freeness, finite generation,
division by two or characteristic assumption is needed. The proof uses
alternating generators and induction over their linear span.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExteriorAlgebra

universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- An alternating degree-two generator has square zero. -/
theorem ιMulti_two_mul_self (x : Fin 2 → M) :
    ιMulti R 2 x * ιMulti R 2 x = 0 := by
  rw [ιMulti_mul_ιMulti]
  apply AlternatingMap.map_eq_zero_of_eq
    (i := Fin.castAdd 2 (0 : Fin 2)) (j := Fin.natAdd 2 (0 : Fin 2))
  · exact (Fin.append_left x x 0).trans (Fin.append_right x x 0).symm
  · decide

/-- Any two homogeneous degree-two exterior elements commute. -/
theorem mul_comm_of_mem_exteriorPower_two {a b : ExteriorAlgebra R M}
    (ha : a ∈ ⋀[R]^2 M) (hb : b ∈ ⋀[R]^2 M) : a * b = b * a := by
  have h : ⋀[R]^2 M ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
    intro x hx
    exact Submodule.mem_iSup_of_mem ⟨2, rfl⟩ hx
  simpa using evenOdd_isSupercommutative (h ha) (h hb)

/-- A homogeneous degree-two exterior square is twice an exterior element. -/
theorem exists_two_nsmul_eq_mul_self_of_mem_exteriorPower_two
    {a : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^2 M) :
    ∃ b : ExteriorAlgebra R M, (2 : ℕ) • b = a * a := by
  rw [← ιMulti_span_fixedDegree (R := R) (M := M) 2] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨0, by simp only [smul_zero, ιMulti_two_mul_self]⟩
  | zero =>
      exact ⟨0, by simp only [smul_zero, zero_mul]⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨b, hb⟩ := ihx
      obtain ⟨c, hc⟩ := ihy
      have hx₂ : x ∈ ⋀[R]^2 M := by simpa only [ιMulti_span_fixedDegree] using hx
      have hy₂ : y ∈ ⋀[R]^2 M := by simpa only [ιMulti_span_fixedDegree] using hy
      have hxy := mul_comm_of_mem_exteriorPower_two hx₂ hy₂
      refine ⟨b + c + x * y, ?_⟩
      calc
        (2 : ℕ) • (b + c + x * y) =
            (2 : ℕ) • b + (2 : ℕ) • c + (2 : ℕ) • (x * y) := by
          rw [smul_add, smul_add]
        _ = x * x + y * y + (x * y + x * y) := by rw [hb, hc, two_nsmul]
        _ = (x + y) * (x + y) := by
          rw [add_mul, mul_add, mul_add, hxy]
          abel
  | smul c x _ ihx =>
      obtain ⟨b, hb⟩ := ihx
      refine ⟨(c * c) • b, ?_⟩
      calc
        (2 : ℕ) • ((c * c) • b) = (c * c) • ((2 : ℕ) • b) := by
          simp only [two_nsmul, smul_add]
        _ = (c * c) • (x * x) := by rw [hb]
        _ = (c • x) * (c • x) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]

end ExteriorAlgebra
