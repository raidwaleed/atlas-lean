/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AmicablePairs.ExceptionalMembers

open MathlibExt.NumberTheory MathlibExt.NumberTheory.TotientChains Real
open ArithmeticFunction (sigma)

/-- Neither strict size test admits equality at the first cutoff. -/
example {n : ℕ} (h : n = 10 ^ 14) (hp : n % 2 = (sigma 1 n - n) % 2) :
    ¬amicableClass 0 n := by
  intro hn
  rcases ((amicableClass_zero n).mp hn).2 with hl | ho | ⟨hg, _⟩
  · exact hl.ne h
  · exact ho hp
  · exact hg.ne h.symm

/-- For the odd prime-power test, equality in the abundancy bound suffices, and at or
above `exp 5000` the ratio does not matter. -/
example {n q k : ℕ} (hn : n ∈ amicableNumbers) (h₀ : ¬amicableClass 0 n)
    (h₁ : ¬amicableClass 1 n) (ho : Odd n) (hl : exp 1500 < n) (hq : q.Prime) (hk : 2 ≤ k)
    (hpow : 15 * amicableScale n < (q : ℝ) ^ k) (hd : q ^ k ∣ n)
    (h : (sigma 1 n : ℝ) / n = 2.5 ∨ exp 5000 ≤ n) : amicableClass 2 n := by
  refine (amicableClass_two n).mpr ⟨hn, h₀, h₁, Or.inr (Or.inl ⟨ho, hl,
    ⟨q, k, hq, hk, hpow, hd⟩, fun hx => ?_⟩)⟩
  exact (h.resolve_right hx.not_ge).le

/-- Below the cutoff an odd member not using the prime-square test must satisfy the bound. -/
example {n : ℕ} (h : amicableClass 2 n) (ho : Odd n) (hx : (n : ℝ) < exp 5000)
    (hs : ¬largestPrimeFactor n ^ 2 ∣ n) : (sigma 1 n : ℝ) / n ≤ 2.5 := by
  rcases ((amicableClass_two n).mp h).2.2.2 with he | hh | hp
  · exact (Nat.not_even_iff_odd.mpr ho he.1).elim
  · exact hh.2.2.2 hx
  · exact (hs hp.2).elim

/-- The cofactor-product cutoff is inclusive. -/
example {n : ℕ} (hn : n ∈ amicableNumbers)
    (he : ∀ i < 5, ¬amicableClass i n ∧ ¬amicableClass i (sigma 1 n - n))
    (h : let b := sigma 1 n - n
         ((n / largestPrimeFactor n : ℕ) : ℝ) * ((b / largestPrimeFactor b : ℕ) : ℝ) =
           (n : ℝ) / (10 * amicableScale n)) : amicableClass 5 n :=
  (amicableClass_five n).mpr ⟨hn, he, h.le⟩

/-- The threshold for the largest prime factor itself is strict. -/
example {n : ℕ} (h : (largestPrimeFactor n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * amicableScale n) :
    ¬amicableClass 6 n := fun hn => ((amicableClass_six n).mp hn).2.2.ne h.symm

/-- The divisor sum of the cofactor uses an inclusive cutoff. -/
example {n : ℕ} (hn : n ∈ amicableNumbers)
    (he : ∀ i < 7, ¬amicableClass i n ∧ ¬amicableClass i (sigma 1 n - n))
    (h : (largestPrimeFactor (sigma 1 (n / largestPrimeFactor n)) : ℝ) = 100 * amicableScale n) :
    amicableClass 7 n := (amicableClass_seven n).mpr ⟨hn, he, h.le⟩

/-- Either order of an amicable pair admits the same witnessing member. -/
example {a b j : ℕ} (hp : {a, b} ∈ amicablePairs) (h : amicableClass j b) :
    {a, b} ∈ amicablePairsWithMember j ∧ {b, a} ∈ amicablePairsWithMember j := by
  rw [Finset.pair_comm b a, and_self]
  exact mem_amicablePairsWithMember_iff.mpr ⟨hp, Or.inr h⟩

/-- A later class excludes earlier classes even when the witness changes partners. -/
example {a b i j : ℕ} (hp : {a, b} ∈ amicablePairs) (h : amicableClass j a)
    (hj : 3 ≤ j) (hi : i < j) : {a, b} ∉ amicablePairsWithMember i := by
  intro hm
  rcases (mem_amicablePairsWithMember_iff.mp hm).2 with ha | hb
  · exact Set.disjoint_left.mp (amicableClass_disjoint hi.ne) ha h
  · exact amicableClass_partner_exclusion hp h hj hi hb
