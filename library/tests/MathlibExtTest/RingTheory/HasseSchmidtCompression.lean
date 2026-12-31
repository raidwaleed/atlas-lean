/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.RingTheory.HasseSchmidtCompression

open HasseSchmidtCompression Polynomial

-- Spacing by one leaves all coefficients unchanged through the chosen length.
example {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (m : ℕ) (hm : 0 < m)
    (D : ℕ → A →ₗ[k] A) (hzero : D 0 = LinearMap.id)
    (hmul : ∀ n ≤ m, ∀ a b, D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b) :
    ∃ E : ℕ → A →ₗ[k] A, E 0 = LinearMap.id ∧ ∀ u ≤ m, D u = E u := by
  obtain ⟨E, _, hE, _, hspace, _⟩ := compress_and_expand 1 m D Nat.one_pos hm hzero
    (by simpa using hmul) (fun u _ _ h => (h (Nat.one_dvd u)).elim)
  exact ⟨E, hE, by simpa using hspace⟩

-- The compressed first coefficient is a derivation with E₁(X) = 1. Degree three lies
-- outside the given length, so D₃ need not vanish even though three is odd.
example (I : Ideal ℤ[X]) (hI : Set.MapsTo (derivative : ℤ[X] →ₗ[ℤ] ℤ[X]) I I) :
    ∃ E : ℕ → ℤ[X] →ₗ[ℤ] ℤ[X], E 1 X = 1 ∧ Set.MapsTo (E 1) I I ∧
      ∀ a b, E 1 (a * b) = a * E 1 b + E 1 a * b := by
  let D (n : ℕ) : ℤ[X] →ₗ[ℤ] ℤ[X] :=
    if n = 0 then LinearMap.id else if n = 1 then 0 else derivative
  have hmul : ∀ n ≤ 2 * 1, ∀ a b,
      D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b := by
    intro n hn a b
    have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [D, Finset.sum_range_succ, derivative_mul, add_comm]
  have hsupp : ∀ u, 1 ≤ u → u ≤ 2 * 1 → ¬ 2 ∣ u → D u = 0 := by
    intro u hu hu' h
    have : u = 1 := by omega
    simp [D, this]
  obtain ⟨E, hE, hzero, hprod, _, hmap⟩ :=
    compress_and_expand 2 1 D (by decide) Nat.one_pos rfl hmul hsupp
  refine ⟨E, ?_, hmap I 1 le_rfl hI, ?_⟩
  · rw [hE 1 le_rfl]
    exact derivative_X
  · intro a b
    simpa [Finset.sum_range_succ, hzero] using hprod 1 le_rfl a b
