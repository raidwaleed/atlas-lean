/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179537WeightedPrimeCongruenceHolds

/-!
# Tests for the weighted prime congruence

The examples specialize `weightedPrimeCongruence_holds` at the small primes two
and three, and at primes with positive, negative, and zero Legendre symbol.
The sequence computation also checks a nonconstant term of the binomial sum.
-/

namespace MathlibExtTest.NumberTheory.OeisA179537WeightedPrimeCongruenceHolds

open MathlibExt.NumberTheory.OeisA179537Wanted

private lemma symbol_negative (n : ℤ) (hn : (n : ZMod 7) ≠ 0)
    (hs : (n : ZMod 7) ^ 3 = -1) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 n = -1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases legendreSym.eq_one_or_neg_one 7 hn with h | h
  · have he := legendreSym.eq_pow 7 n
    rw [h] at he
    norm_num only [Nat.reduceDiv] at he
    rw [hs] at he
    exact False.elim ((by decide : (1 : ZMod 7) ≠ -1) he)
  · exact h

example : a 2 = -63 := by decide

example : (∑ k ∈ Finset.range 2, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) ≡
    74 [ZMOD (4 : ℤ)] := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : legendreSym 7 2 = 1 :=
    (legendreSym.eq_one_iff 7 (by decide)).mpr ⟨3, by decide⟩
  have h := weightedPrimeCongruence_holds 2
  norm_num only [Nat.cast_ofNat, hs] at h
  exact h

example : (∑ k ∈ Finset.range 3, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) ≡
    -15 [ZMOD (9 : ℤ)] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : legendreSym 7 3 = -1 := symbol_negative 3 (by decide) (by decide)
  have h := weightedPrimeCongruence_holds 3
  norm_num only [Nat.cast_ofNat, hs] at h
  exact h

example : (∑ k ∈ Finset.range 5, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) ≡
    -25 [ZMOD (25 : ℤ)] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : legendreSym 7 5 = -1 := symbol_negative 5 (by decide) (by decide)
  have h := weightedPrimeCongruence_holds 5
  norm_num only [Nat.cast_ofNat, hs] at h
  exact h

example : (∑ k ∈ Finset.range 7, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) ≡
    112 [ZMOD (49 : ℤ)] := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : legendreSym 7 7 = 0 := (legendreSym.eq_zero_iff 7 7).mpr (by decide)
  have h := weightedPrimeCongruence_holds 7
  norm_num only [Nat.cast_ofNat, hs] at h
  exact h

example : (∑ k ∈ Finset.range 11, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) ≡
    407 [ZMOD (121 : ℤ)] := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : legendreSym 7 11 = 1 :=
    (legendreSym.eq_one_iff 7 (by decide)).mpr ⟨2, by decide⟩
  have h := weightedPrimeCongruence_holds 11
  norm_num only [Nat.cast_ofNat, hs] at h
  exact h

end MathlibExtTest.NumberTheory.OeisA179537WeightedPrimeCongruenceHolds
