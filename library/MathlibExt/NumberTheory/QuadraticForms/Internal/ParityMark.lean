/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicIncidence
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recognising the zero radical class at two

Modulo two the adjugate of an even symmetric ternary matrix is an outer product.
For determinant twice an odd number this detects whether a vector pairing evenly
with the lattice is itself even, using only whether four divides its quadratic value.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Form (B : Gram) (q : ℤ) : Prop :=
  B.PosDef ∧ (∀ i, 2 ∣ B i i) ∧ B.det = 2 * q ∧ IsCoprime 2 q

private def axis (B : Gram) : Vec := ![B 1 2, -B 0 2, B 0 1]

private theorem outer {B : Gram} (hs : B.IsSymm) (he : ∀ i, 2 ∣ B i i)
    (i j : Fin 3) : (2 : ℤ) ∣ B.adjugate i j - axis B i * axis B j := by
  obtain ⟨a,ha⟩ := he 0
  obtain ⟨b,hb⟩ := he 1
  obtain ⟨c,hc⟩ := he 2
  rw [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [axis, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2, ha, hb, hc] <;>
    ring_nf <;> omega

private theorem adj_mod {B : Gram} (hs : B.IsSymm) (he : ∀ i, 2 ∣ B i i)
    (z : Vec) (i : Fin 3) :
    (2 : ℤ) ∣ (B.adjugate *ᵥ z) i - axis B i * (axis B ⬝ᵥ z) := by
  have h : (2 : ℤ) ∣ ∑ j, (B.adjugate i j - axis B i * axis B j) * z j :=
    Finset.dvd_sum fun j _ => (outer hs he i j).mul_right _
  simpa only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, mulVec,
    dotProduct] using h

theorem even_of_norm {B : Gram} {q : ℤ} {y : Vec} (hB : Form B q) (hp : Parity B y)
    (hn : (4 : ℤ) ∣ y ⬝ᵥ B *ᵥ y) : ∀ i, (2 : ℤ) ∣ y i := by
  choose z hz using hp
  have ht : B *ᵥ y = (2 : ℤ) • z := funext hz
  rw [ht, dotProduct_smul, smul_eq_mul] at hn
  have hdot : (2 : ℤ) ∣ y ⬝ᵥ z := by omega
  have he : B.adjugate *ᵥ z = q • y := by
    have H := congrArg (B.adjugate *ᵥ ·) ht
    rw [adjugate_mulVec_mulVec, hB.2.2.1, mul_smul, mulVec_smul] at H
    ext i
    have H' := congrFun H i
    simp only [Pi.smul_apply, smul_eq_mul] at H' ⊢
    omega
  let t := axis B ⬝ᵥ z
  have hm (i : Fin 3) : (2 : ℤ) ∣ q * y i - axis B i * t := by
    have hh := adj_mod hB.1.isHermitian.isSymm hB.2.1 z i
    rw [he] at hh
    exact hh
  have hsq : (2 : ℤ) ∣ t ^ 2 := by
    have hsum : (2 : ℤ) ∣ ∑ i, (q * y i - axis B i * t) * z i :=
      Finset.dvd_sum fun i _ => (hm i).mul_right _
    have hsum' : (2 : ℤ) ∣ q * (y ⬝ᵥ z) - t * t := by
      convert hsum using 1
      conv => lhs; rhs; rhs; unfold t
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    rw [sq]
    exact (dvd_sub_right (hdot.mul_left q)).mp hsum'
  have htwo : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow hsq
  intro i
  apply hB.2.2.2.dvd_of_dvd_mul_left
  exact (dvd_sub_left (htwo.mul_left _)).mp (hm i)

end NumberTheory.QuadraticForms.Internal.Dyadic
