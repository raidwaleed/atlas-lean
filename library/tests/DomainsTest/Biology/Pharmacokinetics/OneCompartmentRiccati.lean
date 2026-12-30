/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Pharmacokinetics.OneCompartmentRiccati

/-!
# Tests for the scalar Riccati equation of one-compartment control
-/

namespace DomainsTest.Biology.Pharmacokinetics.OneCompartmentRiccati

open Domains.Biology.Pharmacokinetics.OneCompartmentRiccati Set

-- With unit horizon, rates, volume and weights and no terminal weight, the Riccati solution
-- vanishes at the horizon and is nonnegative before it.
example : ∃ P : ℝ → ℝ, P 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ P t := by
  obtain ⟨P, ⟨_, _, hPT⟩, _, hpos, _, _⟩ :=
    riccati_eq_div_hamiltonian 1 1 1 1 1 0 one_pos one_pos one_pos one_pos one_pos le_rfl
  exact ⟨P, hPT, hpos⟩

-- Every solution of the terminal problem is nonnegative, by uniqueness.
example (T k V q r qT : ℝ) (hT : 0 < T) (hk : 0 < k) (hV : 0 < V) (hq : 0 < q) (hr : 0 < r)
    (hqT : 0 ≤ qT) (P' : ℝ → ℝ) (hc : ContDiffOn ℝ 1 P' (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt P' (2 * k * P' t + P' t ^ 2 / (r * V ^ 2) - q) (Icc 0 T) t)
    (hP'T : P' T = qT) : ∀ t ∈ Icc 0 T, 0 ≤ P' t := by
  obtain ⟨P, _, huniq, hpos, _, _⟩ := riccati_eq_div_hamiltonian T k V q r qT hT hk hV hq hr hqT
  intro t ht
  rw [huniq P' hc hd hP'T ht]
  exact hpos t ht

-- Every solution of the Hamiltonian system has a nonvanishing first component on `[0, T]`.
example (T k V q r qT : ℝ) (hT : 0 < T) (hk : 0 < k) (hV : 0 < V) (hq : 0 < q) (hr : 0 < r)
    (hqT : 0 ≤ qT) (X Λ : ℝ → ℝ)
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (-k * X t - Λ t / (r * V ^ 2)) (Icc 0 T) t)
    (hΛ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (-q * X t + k * Λ t) (Icc 0 T) t)
    (hXT : X T = 1) (hΛT : Λ T = qT) : ∀ t ∈ Icc 0 T, X t ≠ 0 := by
  obtain ⟨P, _, _, _, _, hham⟩ := riccati_eq_div_hamiltonian T k V q r qT hT hk hV hq hr hqT
  exact fun t ht => (hham X Λ hX hΛ hXT hΛT t ht).1

-- The Hamiltonian system has a solution whose first component is positive at the horizon.
example : ∃ X Λ : ℝ → ℝ, X 1 = 1 ∧ Λ 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, X t ≠ 0 := by
  obtain ⟨P, _, _, _, ⟨X, Λ, hX, hΛ, hXT, hΛT⟩, hham⟩ :=
    riccati_eq_div_hamiltonian 1 1 1 1 1 0 one_pos one_pos one_pos one_pos one_pos le_rfl
  exact ⟨X, Λ, hXT, hΛT, fun t ht => (hham X Λ hX hΛ hXT hΛT t ht).1⟩

end DomainsTest.Biology.Pharmacokinetics.OneCompartmentRiccati
