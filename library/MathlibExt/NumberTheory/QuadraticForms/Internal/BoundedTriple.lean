/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite search region for integral ternary matrices

Minimise the three diagonal entries in order and fix the signs of two pairings. Comparing
the last generator with a signed sum gives a determinant bound without real projections.
`TernaryGenus.exists_isReduced` also reduces ternary forms, but to other bounds than those for
which `ReceiverSearch` enumerates the candidates.
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal

/- Entry bounds on a reduced ternary polar matrix, including a determinant bound. -/
public structure BoundedTriple (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  /- The first diagonal entry is positive. -/
  pos : 0 < B 0 0
  /- The first diagonal entry does not exceed the second. -/
  le₁ : B 0 0 ≤ B 1 1
  /- The second diagonal entry does not exceed the third. -/
  le₂ : B 1 1 ≤ B 2 2
  /- The first two pairings are nonnegative. -/
  signs : 0 ≤ B 0 1 ∧ 0 ≤ B 0 2
  /- Bounds for the first two pairings. -/
  small : 2 * B 0 1 ≤ B 0 0 ∧ 2 * B 0 2 ≤ B 0 0
  /- Bounds for the last pairing. -/
  last : -B 1 1 ≤ 2 * B 1 2 ∧ 2 * B 1 2 ≤ B 1 1
  /- Bound from subtracting the first generator and adding the second. -/
  sum : 2 * (B 0 1 + B 0 2 - B 1 2) ≤ B 0 0 + B 1 1
  /- Bound on the product of diagonal entries. -/
  bound : B 0 0 * B 1 1 * B 2 2 ≤ 4 * B.det

private theorem scalar_bound (a b c u v w : ℤ) (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 2 * u ≤ a) (hv' : 2 * v ≤ a)
    (hw : -b ≤ 2 * w) (hw' : 2 * w ≤ b) (hs : 2 * (u + v - w) ≤ a + b) :
    a * b * c ≤ 4 * (a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2) := by
  have hb0 := ha.le.trans hb
  have hc0 := hb0.trans hc
  have huv : 4 * (u * v) ≤ a * b := by nlinarith
  rcases le_total 0 w with h | h
  · have u2 : 4 * u ^ 2 ≤ a * b := by nlinarith
    have v2 : 4 * v ^ 2 ≤ a * c := by nlinarith
    have w2 : 4 * w ^ 2 ≤ b * c := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left u2 hc0, mul_le_mul_of_nonneg_left v2 hb0,
      mul_le_mul_of_nonneg_left w2 ha.le, mul_nonneg (mul_nonneg hu hv) h]
  · have hu2 : 2 * u ^ 2 ≤ a * u := by nlinarith
    have hv2 : 2 * v ^ 2 ≤ a * v := by nlinarith
    have hw2 : 2 * w ^ 2 ≤ c * (-w) := by nlinarith
    have hvc : 2 * (v ^ 2) * b ≤ a * v * c :=
      mul_le_mul hv2 hc hb0 (mul_nonneg ha.le hv)
    have ht := mul_le_mul huv (show 2 * (-w) ≤ c by linarith) (by linarith) (mul_nonneg ha.le hb0)
    have hm := mul_le_mul_of_nonneg_left (show u + v - w ≤ b by omega) (mul_nonneg ha.le hc0)
    linarith only [mul_le_mul_of_nonneg_left hu2 hc0, hvc, mul_le_mul_of_nonneg_left hw2 ha.le,
      ht, hm]

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℤ

private def Least (P : M3 → Prop) (i : Fin 3) (B : M3) :=
  P B ∧ ∀ C, P C → B i i ≤ C i i

private theorem attain (P : M3 → Prop) (i : Fin 3) (h : ∃ B, P B)
    (hp : ∀ B, P B → 0 < B i i) : ∃ B, Least P i B := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨_, ⟨C, hC, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ U, P U ∧ U i i = z)
    ⟨0, fun _ ⟨U, hU, hval⟩ => hval ▸ (hp U hU).le⟩ ⟨_, B, hB, rfl⟩
  exact ⟨C, hC, fun U hU => hmin _ ⟨U, hU, rfl⟩⟩

private theorem fixSigns {B : M3} :
    ∃ U : M3, U.det ^ 2 = 1 ∧ (∀ i, (Uᵀ * B * U) i i = B i i) ∧
      0 ≤ (Uᵀ * B * U) 0 1 ∧ 0 ≤ (Uᵀ * B * U) 0 2 := by
  have sign (u : ℤ) : ∃ x : ℤ, x ^ 2 = 1 ∧ 0 ≤ u * x := by
    rcases le_total 0 u with h | h
    · exact ⟨1, by norm_num, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  obtain ⟨x, hx, h1⟩ := sign (B 0 1)
  obtain ⟨y, hy, h2⟩ := sign (B 0 2)
  let U : M3 := diagonal ![1,x,y]
  have htr : Uᵀ = U := by ext i j; simp [U, diagonal_apply, eq_comm]; split <;> simp_all
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rw [det_fin_three]; simp [U, mul_pow, hx, hy]
  · intro i
    have e : ![(1 : ℤ), x, y] i ^ 2 = 1 := by fin_cases i <;> simp [hx, hy]
    rw [htr]
    simp only [U, mul_diagonal, diagonal_mul]
    linarith only [congrArg (fun r => B i i * r) e]
  · rw [htr]; simpa [U] using h1
  · rw [htr]; simpa [U] using h2

private theorem reduced {P : M3 → Prop} {B : M3} (h : Least (Least (Least P 0) 1) 2 B)
    (hp : B.PosDef) (hu : 0 ≤ B 0 1) (hv : 0 ≤ B 0 2)
    (hU : ∀ U : M3, U.det ^ 2 = 1 → P (Uᵀ * B * U)) : BoundedTriple B := by
  have h1 (U : M3) (hd : U.det ^ 2 = 1) (he : (Uᵀ * B * U) 0 0 = B 0 0) :
      B 1 1 ≤ (Uᵀ * B * U) 1 1 := by
    apply h.1.2
    exact ⟨hU U hd, fun C hC => he ▸ h.1.1.2 C hC⟩
  have h2 (U : M3) (hd : U.det ^ 2 = 1) (he : (Uᵀ * B * U) 0 0 = B 0 0)
      (hf : (Uᵀ * B * U) 1 1 = B 1 1) : B 2 2 ≤ (Uᵀ * B * U) 2 2 := by
    apply h.2
    exact ⟨⟨hU U hd, fun C hC => he ▸ h.1.1.2 C hC⟩, fun C hC => hf ▸ h.1.2 C hC⟩
  have s := hp.isHermitian.isSymm
  have h10 := s.apply 0 1
  have h20 := s.apply 0 2
  have h21 := s.apply 1 2
  have hab : B 0 0 ≤ B 1 1 := by
    have a := h.1.1.2 _ (hU !![0,1,0;1,0,0;0,0,1] (by norm_num [det_fin_three]))
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using a
  have hbc : B 1 1 ≤ B 2 2 := by
    have a := h1 !![1,0,0;0,0,1;0,1,0] (by norm_num [det_fin_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using a
  have hu' : 2 * B 0 1 ≤ B 0 0 := by
    have a := h1 !![1,-1,0;0,1,0;0,0,1] (by norm_num [det_fin_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    simp [Matrix.mul_apply, Fin.sum_univ_three, h10] at a
    linarith
  have last (x y : ℤ) :
      0 ≤ x ^ 2 * B 0 0 + 2 * x * y * B 0 1 + y ^ 2 * B 1 1 + 2 * x * B 0 2 + 2 * y * B 1 2 := by
    have a := h2 !![1,0,x;0,1,y;0,0,1] (by simp [det_fin_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    simp [Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21] at a
    linarith
  have hv' : 2 * B 0 2 ≤ B 0 0 := by linarith [last (-1) 0]
  have hw : -B 1 1 ≤ 2 * B 1 2 := by linarith [last 0 1]
  have hw' : 2 * B 1 2 ≤ B 1 1 := by linarith [last 0 (-1)]
  have ht : 2 * (B 0 1 + B 0 2 - B 1 2) ≤ B 0 0 + B 1 1 := by linarith [last (-1) 1]
  have h0 : 0 < B 0 0 := hp.diag_pos
  refine ⟨h0, hab, hbc, ⟨hu,hv⟩, ⟨hu',hv'⟩, ⟨hw,hw'⟩, ht, ?_⟩
  rw [det_fin_three, h10, h20, h21]
  linarith only [scalar_bound _ _ _ _ _ _ h0 hab hbc hu hv hu' hv' hw hw' ht]

/- A nonempty family of positive integral triples closed under unimodular substitutions
contains a representative in the bounded search region. -/
public theorem exists_boundedTriple (P : Matrix (Fin 3) (Fin 3) ℤ → Prop) (h : ∃ B, P B)
    (hp : ∀ B, P B → B.PosDef)
    (hc : ∀ B, P B → ∀ U : Matrix (Fin 3) (Fin 3) ℤ, U.det ^ 2 = 1 → P (Uᵀ * B * U)) :
    ∃ B, P B ∧ BoundedTriple B := by
  have m0 := attain P 0 h fun B hB => (hp B hB).diag_pos
  have m1 := attain (Least P 0) 1 m0 fun B hB => (hp B hB.1).diag_pos
  obtain ⟨B, hB⟩ := attain (Least (Least P 0) 1) 2 m1 fun B hB => (hp B hB.1.1).diag_pos
  obtain ⟨U, hU, he, hu, hv⟩ := fixSigns (B := B)
  have hD := hc B hB.1.1.1 U hU
  have h0 : Least P 0 (Uᵀ * B * U) := ⟨hD, fun C hC => (he 0).trans_le (hB.1.1.2 _ hC)⟩
  have h1 : Least (Least P 0) 1 (Uᵀ * B * U) := ⟨h0, fun C hC => (he 1).trans_le (hB.1.2 _ hC)⟩
  exact ⟨_, hD, reduced (P := P) ⟨h1, fun C hC => (he 2).trans_le (hB.2 _ hC)⟩
    (hp _ hD) hu hv (hc _ hD)⟩

end NumberTheory.QuadraticForms.Internal
