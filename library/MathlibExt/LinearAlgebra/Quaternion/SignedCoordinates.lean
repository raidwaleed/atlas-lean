/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Left multiplication by rational quaternions

`quaternion_left_lcd` identifies the action on coordinate columns and the least common
denominator of each row and column of the matrix of a unit quaternion.
-/

open Set
open scoped Matrix

namespace MathlibExt

/-- **Left multiplication and denominators.** In the ordered basis `1, i, j, k` of the rational
quaternions, the matrix `L q` sends the coordinate column of any `r` to that of `q * r`.
On quaternions of squared norm one, `L` is injective, preserves one and products, and satisfies
`(L q)ᵀ * L q = L q * (L q)ᵀ = 1`. Each row and each column of `L q` then has the same least
common denominator as the four coordinates of `q`, using reduced rational denominators.
Only the orthogonality identities require the norm-one restriction. -/
public theorem quaternion_left_lcd :
    (let x := fun q : Quaternion ℚ => ![q.re, q.imI, q.imJ, q.imK]
     let L := fun q : Quaternion ℚ => !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, -q.imK, q.imJ;
       q.imJ, q.imK, q.re, -q.imI; q.imK, -q.imJ, q.imI, q.re]
     let D := fun v : Fin 4 → ℚ => Finset.univ.lcm (fun i => (v i).den)
     let U := {q : Quaternion ℚ | Quaternion.normSq q = 1}
     (∀ q r, L q *ᵥ x r = x (q * r)) ∧ InjOn L U ∧ L 1 = 1 ∧
       (∀ q ∈ U, ∀ r ∈ U, L (q * r) = L q * L r) ∧ ∀ q ∈ U,
         (L q)ᵀ * L q = 1 ∧ L q * (L q)ᵀ = 1 ∧
           ∀ i, D (L q i) = D (x q) ∧ D ((L q)ᵀ i) = D (x q)) := by
  intro x L D U
  have hact (q r) : L q *ᵥ x r = x (q * r) := by
    funext i
    fin_cases i <;> simp [L, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  -- Identify the displayed matrix with the regular representation in the same basis.
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℚ) 0 (-1)
  have hL : L = ⇑(Algebra.leftMulMatrix b) := by
    funext q
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨r, rfl⟩ := (Quaternion.equivTuple ℚ).surjective v
    exact (hact q r).trans (Algebra.leftMulMatrix_mulVec_repr b q r).symm
  have hone : L 1 = 1 := by rw [hL, map_one]
  have hmul (q r) : L (q * r) = L q * L r := by rw [hL, map_mul]
  refine ⟨hact, ?_, hone, fun q _ r _ => hmul q r, ?_⟩
  · rw [hL]
    exact (Algebra.leftMulMatrix_injective b).injOn
  intro q hq
  change Quaternion.normSq q = 1 at hq
  have ht : (L q)ᵀ = L (star q) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, ← hmul, Quaternion.star_mul_self, hq, Quaternion.coe_one, hone]
  · rw [ht, ← hmul, Quaternion.self_mul_star, hq, Quaternion.coe_one, hone]
  -- Signs do not change denominators, and the lcm ignores their order.
  intro i
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  fin_cases i <;> constructor <;> simp [D, huniv, L, x] <;> ac_rfl

end MathlibExt
