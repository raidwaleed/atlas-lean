/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GCDMonoid.Nat
import MathlibExt.Algebra.StrongDivisibility.DivisorFactors

/-! # Tests for strong divisibility and divisor factors -/

open MathlibExt Finset

namespace StrongDivisibilityTest

-- The zeroth term need not be nonzero, and the term at an even positive index
-- differs by a nontrivial unit from the positive gcd representative.
private def signed (n : ℕ) : ℤ := if n = 0 then 0 else if 2 ∣ n then -2 else 2

private theorem signed_strong : StrongDivisibility signed := by
  have h (n : ℕ) (hn : 0 < n) : Associated (signed n) 2 := by
    rw [signed, ite_eq_right hn.ne']
    split
    · exact (Associated.refl (2 : ℤ)).neg_left
    · exact Associated.refl _
  apply StrongDivisibility.of_associated_gcd
  · exact fun n hn ↦ ne_zero_of_dvd_ne_zero (by decide : (2 : ℤ) ≠ 0) (h n hn).dvd
  intro m n hm hn
  exact (h _ (Nat.gcd_pos_of_pos_left n hm)).trans
    ((associated_gcd_left_iff.mpr dvd_rfl).trans ((h m hm).gcd (h n hn)).symm)

/-- The common-divisor test applies directly to signed terms. -/
example (x : ℤ) : x ∣ signed 2 ↔ x ∣ signed 4 ∧ x ∣ signed 6 :=
  signed_strong.dvd_gcd_iff (m := 4) (n := 6) (by decide) (by decide)

/-- At one the family of proper factors is empty, so the new factor is the term itself. -/
example {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] {a : ℕ → R}
    (ha : StrongDivisibility a) : ∃! x : R, x ≠ 0 ∧ a 1 = x := by
  have h := ha.extend_factorization (n := 1) Nat.one_pos (fun _ ↦ 1) (by
    intro j
    have hj := j.property
    simp at hj)
  simpa using h.2

/-- The unique factors retain the sign at index two, not just its associate class. -/
example :
    let b := signed_strong.existsUnique_divisorFactors.exists.choose
    b 1 = 2 ∧ b 2 = -1 ∧ b 3 = 1 := by
  let f (i : ℕ) : ℤ := (if i = 1 then 2 else 1) * (if i = 2 then -1 else 1)
  have h := signed_strong.existsUnique_divisorFactors
  have eq : h.exists.choose = fun n ↦ f n.val := by
    refine h.unique h.exists.choose_spec ⟨?_, ?_⟩
    · intro n
      dsimp [f]
      split <;> split <;> decide
    intro n
    change signed n.val = ∏ d : n.val.divisors, f d.val
    rw [prod_coe_sort]
    rw [signed, ite_eq_right n.ne_zero]
    have ht : 2 ∈ n.val.divisors ↔ 2 ∣ n.val := Nat.mem_divisors.trans (and_iff_left n.ne_zero)
    simp only [f, prod_mul_distrib, prod_ite_eq', Nat.one_mem_divisors.mpr n.ne_zero, ht, ite_true]
    split <;> decide
  change h.exists.choose 1 = 2 ∧ h.exists.choose 2 = -1 ∧ h.exists.choose 3 = 1
  rw [eq]
  decide

/-- At `N = 1` there is no pair of incomparable indices. -/
example {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] (b : ℕ → R) (hb : b 1 ≠ 0) :
    ∀ n ∈ Icc 1 (1 : ℕ), ∀ z, (∏ i ∈ Icc 1 n, b i) ∣ z ↔
      ∀ j ∈ Icc 1 n, (∏ d ∈ j.divisors, b d) ∣ z := by
  apply (StrongDivisibility.prefix_lcm_iff 1 (b := b) (by simpa using hb)).mpr
  intro n hn j hj
  have hn' := (mem_Icc.mp hn).2
  obtain ⟨hj1, hjn⟩ := mem_Ico.mp hj
  exact ((not_lt_of_ge (hn'.trans hj1)) hjn).elim

/-- Repeating a nonunit at the incomparable indices two and three breaks the prefix test. -/
example : ¬ (∀ n ∈ Icc 1 (3 : ℕ), ∀ z : ℤ, (∏ _i ∈ Icc 1 n, (2 : ℤ)) ∣ z ↔
    ∀ j ∈ Icc 1 n, (∏ _d ∈ j.divisors, (2 : ℤ)) ∣ z) := by
  intro h
  have hp := (StrongDivisibility.prefix_lcm_iff 3 (b := fun _ ↦ (2 : ℤ))
    (fun _ _ ↦ by decide)).mp h 3 (by decide) 2 (by decide) (by decide)
  exact (by decide : ¬ ((2 : ℤ) = 1 ∨ (2 : ℤ) = -1)) (Int.isUnit_iff.mp (isRelPrime_self.mp hp))

end StrongDivisibilityTest
