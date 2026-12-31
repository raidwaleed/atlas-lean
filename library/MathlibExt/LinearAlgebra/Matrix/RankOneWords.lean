/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Products between rank-one factors

`MathlibExt.collapse_rankOne_runs` reduces a word in a matrix and an outer product to a
scalar multiple of the word with just the two outer powers and one copy of the outer product.
-/

open Matrix

namespace MathlibExt

/-- **Products between rank-one factors.** Let `B` be a square matrix over a commutative
semiring with finite index type and put `A = u vᵀ`. For natural numbers `l`, `r` and a list
`js` of natural numbers, start with `B ^ l * A`, append `B ^ j * A` for each `j` in order,
and finish with `B ^ r`. This word with `js.length + 1` copies of `A` equals `B ^ l * A * B ^ r`
scaled by the product of the pairings `vᵀ B ^ j u`. An empty list gives scalar one, and `j = 0`
allows adjacent copies of `A`.
The identity also holds for zero vectors and an empty index type: it requires no division. -/
public theorem collapse_rankOne_runs {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι ι R) (u v : ι → R) (l r : ℕ) (js : List ℕ) :
    let A := vecMulVec u v
    B ^ l * A * (js.map fun j ↦ B ^ j * A).prod * B ^ r =
      (js.map fun j ↦ v ⬝ᵥ (B ^ j *ᵥ u)).prod • (B ^ l * A * B ^ r) := by
  intro A
  have step (j : ℕ) : A * B ^ j * A = (v ⬝ᵥ (B ^ j *ᵥ u)) • A := by
    unfold A
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, vecMulVec_smul]
  have inner : A * (js.map fun j ↦ B ^ j * A).prod =
      (js.map fun j ↦ v ⬝ᵥ (B ^ j *ᵥ u)).prod • A := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, step, Matrix.smul_mul,
        ih, smul_smul, List.map_cons, List.prod_cons]
  rw [mul_assoc (B ^ l) A, inner, Matrix.mul_smul, Matrix.smul_mul]

/-- **Products between real rank-one factors.** Let `n ≥ 1`, let `B` be a real `n × n` matrix,
and let `A = u vᵀ` for nonzero real vectors `u` and `v`. For natural exponents `l`, `r` and
interior exponents `js` in order, the word with `js.length + 1` copies of `A` equals
`B ^ l * A * B ^ r` scaled by the product of `vᵀ B ^ j u` over `js`. The empty product is one,
and a zero interior exponent allows consecutive copies of `A`. The dimension and nonzero
hypotheses specify the rank-one case but are not needed by `collapse_rankOne_runs`. -/
public theorem collapse_rankOne_runs_real {n : ℕ} (_hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (_hu : u ≠ 0) (_hv : v ≠ 0)
    (l r : ℕ) (js : List ℕ) :
    let A := vecMulVec u v
    B ^ l * A * (js.map fun j ↦ B ^ j * A).prod * B ^ r =
      (js.map fun j ↦ v ⬝ᵥ ((B ^ j).mulVec u)).prod • (B ^ l * A * B ^ r) :=
  collapse_rankOne_runs B u v l r js

end MathlibExt
