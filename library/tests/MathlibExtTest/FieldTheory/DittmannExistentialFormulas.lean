/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.DittmannExistentialFormulas

/-!
# Tests for the existential formulas

Assume the hypotheses of the two theorems on `M`, `v` and the prime `p`, and let `n > 2` with
`p ∤ n`. The test inputs `p`, `1` and `p⁻¹` have values `1`, `0` and `-1`.

* `p * y ^ n = p + p ^ n` has a solution `y`, and `p * y ^ n = p + 1` has none.
* `y ^ n = 1 + p` has a solution `y`, and `y ^ n = 1 + p * p⁻¹ ^ n` has none.
-/

open WantedExt.Logic.DittmannMaximalIdealFormulaWanted
open WantedExt.Logic.DittmannValuationRingFormulaWanted

variable {M : Type*} [Field M] [CharZero M] (p : ℕ) (hp : p.Prime) (v : AddValuation M (WithTop ℚ))
  (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
  (hv_onto : ∀ k : ℤ, ∃ x : M, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
  (hvp : v (p : M) = 1)
  (hcomplete : ∀ s : ℕ → M,
    (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
      ∃ L : M, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
  (n : ℕ) (hn : 2 < n) (hpn : ¬p ∣ n)

include hp hv hv_onto hvp hcomplete hn hpn

example : ∃ y : M, (p : M) * y ^ n = p + (p : M) ^ n :=
  (existential_formula_for_maximal_ideal p hp v hv hv_onto hvp hcomplete n hn hpn p).1
    (hvp ▸ one_pos)

example : ¬∃ y : M, (p : M) * y ^ n = p + 1 := by
  have h := existential_formula_for_maximal_ideal p hp v hv hv_onto hvp hcomplete n hn hpn 1
  rw [one_pow, v.map_one] at h
  exact fun hy => lt_irrefl _ (h.2 hy)

example : ∃ y : M, y ^ n = 1 + p := by
  have h := existential_formula_for_valuation_ring p hp v hv hv_onto hvp hcomplete n hn hpn 1
  rw [one_pow, mul_one, v.map_one] at h
  exact h.1 le_rfl

example : ¬∃ y : M, y ^ n = 1 + (p : M) * (p : M)⁻¹ ^ n := by
  rw [← existential_formula_for_valuation_ring p hp v hv hv_onto hvp hcomplete n hn hpn]
  intro h
  have h1 : v ((p : M) * (p : M)⁻¹) = 0 := by
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), v.map_one]
  rw [v.map_mul, hvp] at h1
  exact (add_pos_of_pos_of_nonneg one_pos h).ne' h1
