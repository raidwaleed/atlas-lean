/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryArithmetic
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryStages
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detecting dependent fourth vectors

For a dependent fourth vector the first two pairings force a particular integer to be a
square. Testing just those two pairings leaves only the case where one can change to a
triple of norms one, one and two.
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal

private def minor (T : Matrix (Fin 3) (Fin 3) ℤ) : ℤ := T 0 0 * T 1 1 - T 0 1 ^ 2

private def radicand (T : Matrix (Fin 3) (Fin 3) ℤ) (t x y : ℤ) : ℤ :=
  Receiver.det T * (2 * t * minor T - T 1 1 * x ^ 2 + 2 * T 0 1 * x * y - T 0 0 * y ^ 2)

private theorem square_condition (A : Extension) (hs : A.T.IsSymm) (hd : A.discriminant = 0) :
    ∃ u : ℤ, u * u = radicand A.T A.t (A.b 0) (A.b 1) := by
  refine ⟨minor A.T * A.b 2 - (A.T 1 1 * A.T 0 2 - A.T 0 1 * A.T 1 2) * A.b 0 -
    (A.T 0 0 * A.T 1 2 - A.T 0 1 * A.T 0 2) * A.b 1, ?_⟩
  have h10 : A.T 1 0 = A.T 0 1 := hs.apply 0 1
  have h20 : A.T 2 0 = A.T 0 2 := hs.apply 0 2
  have h21 : A.T 2 1 = A.T 1 2 := hs.apply 1 2
  have H : minor A.T * A.discriminant = 0 := by rw [hd, mul_zero]
  simp only [radicand, Extension.discriminant, ← Receiver.det_eq, Receiver.det, minor,
    adjugate_fin_three,
    dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.of_apply] at H ⊢
  linear_combination -H

private def exceptional (S : Stage) (x y : ℤ) : Prop :=
  S.T 0 0 = 2 ∧ S.T 0 1 = 0 ∧ S.T 1 1 = 4 ∧ S.test = 7 ∧ x = 0 ∧ (y = 7 ∨ y = -7)

private instance instDecidableExceptional (S : Stage) (x y : ℤ) :
    Decidable (exceptional S x y) := by
  unfold exceptional
  infer_instance

private def check (S : Stage) (i j : ℕ) : Bool :=
  let x := (i : ℤ) - 11
  let y := (j : ℤ) - 15
  let a := radicand S.T S.test x y
  decide (x ^ 2 > 2 * (S.test : ℤ) * S.T 0 0 ∨ y ^ 2 > 2 * (S.test : ℤ) * S.T 1 1 ∨
    Int.sqrt a * Int.sqrt a ≠ a ∨ exceptional S x y)

private def checkStage (S : Stage) : Bool :=
  decide (0 < Receiver.det S.T ∧ (∀ i, 2 ∣ S.T i i) ∧ 2 * (S.test : ℤ) * S.T 0 0 < 144 ∧
    2 * (S.test : ℤ) * S.T 1 1 < 256) &&
  (List.range 23).all fun i => (List.range 31).all fun j => check S i j

private theorem all_checked : stages.all checkStage = true := by
  decide +kernel

/- The listed ternary forms have positive determinant and even diagonal. -/
public theorem Stage.det_even {S : Stage} (hs : S ∈ stages) :
    0 < S.T.det ∧ ∀ i, 2 ∣ S.T i i := by
  have h := List.all_eq_true.mp all_checked S hs
  simp only [checkStage, Bool.and_eq_true, decide_eq_true_eq, Receiver.det_eq] at h
  exact ⟨h.1.1, h.1.2.1⟩

/- At a listed stage with symmetric ternary matrix, zero bordered determinant under the bounds for
the first two pairings forces test norm 7, entries `T 0 0 = 2`, `T 0 1 = 0`, `T 1 1 = 4` and
pairings `b 0 = 0`, `b 1 = ±7`. -/
public theorem Stage.singular {S : Stage} (hs : S ∈ stages) (b : Fin 3 → ℤ)
    (hsym : S.T.IsSymm) (hd : (Extension.mk S.T b S.test).discriminant = 0)
    (h0 : b 0 ^ 2 ≤ 2 * (S.test : ℤ) * S.T 0 0) (h1 : b 1 ^ 2 ≤ 2 * (S.test : ℤ) * S.T 1 1) :
    S.T 0 0 = 2 ∧ S.T 0 1 = 0 ∧ S.T 1 1 = 4 ∧ S.test = 7 ∧ b 0 = 0 ∧
      (b 1 = 7 ∨ b 1 = -7) := by
  have h := List.all_eq_true.mp all_checked S hs
  simp only [checkStage, Bool.and_eq_true, decide_eq_true_eq] at h
  have hu : -11 ≤ b 0 ∧ b 0 ≤ 11 := by constructor <;> nlinarith [h0, h.1.2.2.1]
  have hv : -15 ≤ b 1 ∧ b 1 ≤ 15 := by constructor <;> nlinarith [h1, h.1.2.2.2]
  have hi : (b 0 + 11).toNat ∈ List.range 23 := by rw [List.mem_range]; omega
  have hj : (b 1 + 15).toNat ∈ List.range 31 := by rw [List.mem_range]; omega
  have H := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ hi) _ hj
  have hx : ((b 0 + 11).toNat : ℤ) - 11 = b 0 := by omega
  have hy : ((b 1 + 15).toNat : ℤ) - 15 = b 1 := by omega
  have hz := (Int.exists_mul_self _).mp (square_condition ⟨S.T,b,S.test⟩ hsym hd)
  simp only [check, hx, hy, decide_eq_true_eq] at H
  exact ((H.resolve_left (not_lt.mpr h0)).resolve_left (not_lt.mpr h1)).resolve_left
    (not_not.mpr hz)

end NumberTheory.QuadraticForms.Internal
