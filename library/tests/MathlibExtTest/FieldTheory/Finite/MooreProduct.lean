/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.MooreProduct
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests for Moore determinant normalizations and the empty basis -/

open MathlibExt Matrix Polynomial Finset

-- The two products on (1, X) in characteristic three are genuinely different.
example :
    let x : Fin 2 → (ZMod 3)[X] := ![1, X]
    let v := fun a : Fin 2 → ZMod 3 ↦ ∑ i, algebraMap (ZMod 3) (ZMod 3)[X] (a i) * x i
    let S := univ.filter (fun a : Fin 2 → ZMod 3 ↦ ∃ i, a i = 1 ∧ ∀ j, i < j → a j = 0)
    let T := univ.filter (fun a : Fin 2 → ZMod 3 ↦ ∃ i, a i = 1 ∧ ∀ j, j < i → a j = 0)
    (∏ a ∈ S, v a) = X ^ 3 - X ∧ (∏ a ∈ T, v a) = -(X ^ 3 - X) ∧
      (∏ a ∈ S, v a) ≠ ∏ a ∈ T, v a := by
  intro x v S T
  have h := moore_det_normalized_vectors (K := ZMod 3) 2 (by decide) x
  have hd : (of fun i j : Fin 2 ↦ x i ^ (Fintype.card (ZMod 3) ^ j.val)).det = X ^ 3 - X := by
    rw [det_fin_two]
    simp [x, ZMod.card]
  have hs : (∏ a ∈ S, v a) = X ^ 3 - X := by
    refine Eq.trans ?_ (h.1.symm.trans hd)
    apply prod_congr _ (fun _ _ ↦ rfl)
    ext a
    simp [S]
  have ht : (∏ a ∈ T, v a) = -(X ^ 3 - X) := by
    refine Eq.trans ?_ (h.2.1.trans ?_)
    · apply prod_congr _ (fun _ _ ↦ rfl)
      ext a
      simp [T]
    · rw [hd, show 2 * (2 - 1) / 2 = (1 : ℕ) by decide, pow_one, neg_one_mul]
  refine ⟨hs, ht, ?_⟩
  rw [hs, ht]
  intro he
  have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) he
  simp [coeff_X_pow, coeff_X] at hc
  exact (by decide : (1 : ZMod 3) ≠ -1) hc

-- The one-element basis has Moore determinant (1,0), a nonzero zero divisor.
example :
    let x : Fin 1 → ZMod 3 × ZMod 3 := fun _ ↦ (1, 0)
    let y := fun i : Fin 2 ↦ if h : i.val < 1 then C (x ⟨i.val, h⟩) else X
    (of fun i j : Fin 2 ↦ y i ^ (3 ^ j.val)).det =
      C (x 0) * ∏ a : Fin 1 → ZMod 3, (X - C (a 0 • x 0)) := by
  intro x y
  have hx : LinearIndependent (ZMod 3) x := linearIndependent_unique_iff.mpr (by decide +revert)
  have h := (moore_subspace_polynomial 1 _ (Module.Basis.span hx)).1
  simpa [Module.Basis.coe_span_apply, ZMod.card, det_unique, y, Algebra.smul_def] using h

example : (∏ a : Fin 0 → ZMod 3, (X - C (∑ i, a i * (0 : ZMod 3)))) = X := by
  let V : Submodule (ZMod 3) (ZMod 3) := ⊥
  let b : Module.Basis (Fin 0) (ZMod 3) V := Module.Basis.empty _
  exact (moore_subspace_polynomial 0 V b).2.2.2 rfl |>.2
