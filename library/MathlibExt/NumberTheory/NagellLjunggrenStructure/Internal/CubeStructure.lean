/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalReduction

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Lifting the exponent forces the odd exponent in the composite case to be a multiple of 3.
public theorem cube_structure {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 29 ≤ n.minFac) :
    n.Prime ∨ ∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ∣ x - 1 ∧ (n = p ^ 3 ∨ p ^ 9 ∣ n) := by
  rcases cube_prime_power hx hy hn h hm with hp | ⟨p, e, hp, hp29, hd, he, ⟨k, hk⟩⟩
  · exact Or.inl hp
  have hd3 := ramified_dvd_factorization hx (by omega) (by omega) hp
    (hp.odd_of_ne_two (by omega)) hd h
  rw [he, Nat.factorization_pow_self hp] at hd3
  refine Or.inr ⟨p, hp, hp29, hd, ?_⟩
  rcases (show e = 3 ∨ 9 ≤ e by omega) with rfl | h9
  · exact Or.inl he
  · rw [he]
    exact Or.inr (pow_dvd_pow p h9)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
