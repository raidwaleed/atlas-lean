/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsComplete

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsComplete

/-- Nonzero positive test for `bisector_equation_int_solution` on `(1, -7, 3)`. -/
theorem bisector_equation_int_solution_one_neg_seven_three :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ d m n : ℕ, 1 < d ∧ Squarefree d ∧ (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧ 0 < m ∧
          0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))
          (1, -7, 3) = t ∨ (-7, 1, 3) = t) ∨
        ∃ n : ℕ, 0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n))
          (1, -7, 3) = t ∨ (-7, 1, 3) = t) :=
  bisector_equation_int_solution 1 (-7) 3 (by norm_num) (by norm_num)

/-- Nonzero positive test for `strictPrimitivePrimes_eq_split`: `7` splits in `ℚ(√2)`. -/
theorem strictPrimitivePrimes_eq_split_two_seven (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = (2 : ℤ)) :
    ((Ideal.span {(7 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have heq := strictPrimitivePrimes_eq_split (2 : ℤ) (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree K hK s hs (Or.inr (Or.inr (by decide)))
  have h7 : 7 ∈ strictPrimitivePrimes 2 := seven_mem_strictPrimitivePrimes_two
  rw [heq] at h7
  exact h7.2

/-- Nonzero positive test for `strictPrimitivePrimes_eq_split_insert_two`: `2 ∈ S(5)`. -/
theorem strictPrimitivePrimes_eq_split_insert_two_five (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = (5 : ℤ))
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    2 ∈ strictPrimitivePrimes 5 := by
  have heq := strictPrimitivePrimes_eq_split_insert_two (5 : ℤ) (by norm_num)
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree K hK s hs (by norm_num) hη
  rw [heq]
  exact Set.mem_insert 2 _

/-- Negative boundary test for `bisector_equation_int_solution`: dropping `|a| ≠ |b|` at
`(0, 0, 1)` satisfies the bisector equation `(a - c)^2 * (b^2 + 1) = (b - c)^2 * (a^2 + 1)`,
yet fails the conclusion because `negPellF d k ≠ 0` for every odd `k` and `d > 1`. -/
theorem bisector_equation_int_solution_boundary_eq_abs :
    ((0 : ℤ) - 1) ^ 2 * ((0 : ℤ) ^ 2 + 1) = ((0 : ℤ) - 1) ^ 2 * ((0 : ℤ) ^ 2 + 1) ∧
    ¬ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ d m n : ℕ, 1 < d ∧ Squarefree d ∧ (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧ 0 < m ∧
          0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))
          (0, 0, 1) = t ∨ (0, 0, 1) = t) ∨
        ∃ n : ℕ, 0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n))
          (0, 0, 1) = t ∨ (0, 0, 1) = t) := by
  refine ⟨rfl, ?_⟩
  have hFne : ∀ (d : ℕ), 1 < d → (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) →
      ∀ k : ℕ, Odd k → negPellF d k ≠ 0 := by
    intro d hd hneg k hk h0
    have hnorm := (negPell_sequences_basic d hd hneg).1 k
    rw [h0, zero_pow two_ne_zero, zero_sub, hk.neg_one_pow] at hnorm
    have h1 : (d : ℤ) * negPellG d k ^ 2 = 1 := by linarith
    have hd1 : (2 : ℤ) ≤ (d : ℤ) := by omega
    have hsq : (0 : ℤ) ≤ negPellG d k ^ 2 := sq_nonneg _
    rcases eq_or_lt_of_le hsq with hsq0 | hsqpos
    · rw [← hsq0, mul_zero] at h1; norm_num at h1
    · nlinarith
  rintro ⟨s, hs, ⟨d, m, n, hd, -, hneg, hm, hn, hpair | hpair⟩ | ⟨n, hn, hpair | hpair⟩⟩
  · have h0 : s * negPellF d ((2 * m - 1) * (2 * n - 1)) = 0 :=
      (congrArg Prod.fst hpair).symm
    have hodd : Odd ((2 * m - 1) * (2 * n - 1)) :=
      Odd.mul ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
    exact hFne d hd hneg _ hodd (by rcases hs with rfl | rfl <;> simpa using h0)
  · have h0 : s * negPellF d ((2 * m - 1) * (2 * n - 1)) = 0 :=
      (congrArg Prod.fst hpair).symm
    have hodd : Odd ((2 * m - 1) * (2 * n - 1)) :=
      Odd.mul ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
    exact hFne d hd hneg _ hodd (by rcases hs with rfl | rfl <;> simpa using h0)
  · have h0 : s * negPellF 2 (2 * n - 1) = 0 := (congrArg Prod.fst hpair).symm
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    exact hFne 2 (by norm_num) ⟨1, 1, by norm_num⟩ _ hodd
      (by rcases hs with rfl | rfl <;> simpa using h0)
  · have h0 : s * negPellF 2 (2 * n - 1) = 0 := (congrArg Prod.fst hpair).symm
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    exact hFne 2 (by norm_num) ⟨1, 1, by norm_num⟩ _ hodd
      (by rcases hs with rfl | rfl <;> simpa using h0)

end MathlibExtTest.NumberTheory.GeneralPellBisectorsComplete
