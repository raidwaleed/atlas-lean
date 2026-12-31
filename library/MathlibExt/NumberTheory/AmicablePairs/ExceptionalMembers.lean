/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AmicablePairs
public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Cofactors
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # Exceptional members of amicable pairs

The first three tests classify a member independently of its partner's earlier classes.
Starting at index three, the exclusion of earlier classes applies to both members.
The cutoffs below apply to individual numbers, not to logarithmic intervals for pair sums.
-/

open ArithmeticFunction (sigma)
open Real

namespace MathlibExt.NumberTheory

open TotientChains

/-- A natural number `n` is amicable exactly when it and `b = σ(n) - n` are positive and
distinct and the proper divisors of `b` sum to `n`. -/
public theorem mem_amicableNumbers_iff_properDivisors (n : ℕ) :
    let b := sigma 1 n - n
    n ∈ amicableNumbers ↔ 0 < n ∧ 0 < b ∧ n ≠ b ∧ (∑ d ∈ b.properDivisors, d) = n := by
  intro b
  constructor
  · intro hn
    have h : {n, b} ∈ amicablePairs := (amicable_partner_iff hn).mpr rfl
    obtain ⟨hn, hb, hne, _, hsum⟩ := mem_amicablePairs_iff.mp h
    exact ⟨hn, hb, hne, by rw [(properDivisors_sum_and_abundancyIndex b).1, hsum,
      Nat.add_sub_cancel]⟩
  · rintro ⟨hn, hb, hne, hsum⟩
    exact mem_amicableNumbers_iff.mpr ⟨b, n, b, rfl, hn, hb, hne,
      (properDivisors_sum_and_abundancyIndex n).1, hsum⟩

/-- Removing one copy of the largest prime factor of an amicable number leaves a positive
integer. -/
public theorem amicable_cofactor_pos {n : ℕ} (hn : n ∈ amicableNumbers) :
    0 < n / largestPrimeFactor n := by
  have h₁ : n ≠ 1 := fun he => amicable_exclusions.2.1 (he ▸ hn)
  have h₀ := ((mem_amicableNumbers_iff_properDivisors n).mp hn).1
  have he := div_largestPrimeFactor_mul (n := n) (by omega)
  exact Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at he; omega

/-- The scale `L(x)` for exceptional amicable members, using the ceiling of the natural
logarithm before taking the square root. Only arguments `x ≥ 1` are needed. -/
@[expose] public noncomputable def amicableScale (x : ℝ) : ℝ :=
  exp (√(⌈log x⌉ : ℝ) / 5)

/-- Membership of `n` in the exceptional class `Aⱼ`. Only amicable numbers qualify. Every
earlier class must miss `n`, and for `j ≥ 3` it must also miss the unique partner `σ(n) - n`.
Indices outside `0,…,7` give the empty class. -/
@[expose] public def amicableClass (j n : ℕ) : Prop :=
  let b := sigma 1 n - n
  let L := amicableScale n
  n ∈ amicableNumbers ∧
  (∀ i : Fin j, ¬amicableClass i.val n ∧ (3 ≤ j → ¬amicableClass i.val b)) ∧
  match j with
  | 0 => n < 10 ^ 14 ∨ n % 2 ≠ b % 2 ∨ (10 ^ 14 < n ∧ (n : ℝ) < exp 300 ∧ ¬4 ∣ sigma 1 n)
  | 1 => 4 * log (log n) < (n.primeFactors.card : ℝ)
  | 2 =>
    let pp := ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ 15 * L < (q : ℝ) ^ k ∧ q ^ k ∣ n
    (Even n ∧ exp 750 < n ∧ pp) ∨
      (Odd n ∧ exp 1500 < n ∧ pp ∧ ((n : ℝ) < exp 5000 → (n.abundancyIndex : ℝ) ≤ 2.5)) ∨
      (exp 300 < n ∧ largestPrimeFactor n ^ 2 ∣ n)
  | 3 => ¬4 ∣ sigma 1 n
  | 4 => ∃ q : ℕ, q.Prime ∧ 31 * L < q ∧ q ∣ n.gcd b
  | 5 => ((n / largestPrimeFactor n : ℕ) : ℝ) * ((b / largestPrimeFactor b : ℕ) : ℝ) ≤
      (n : ℝ) / (10 * L)
  | 6 => (n : ℝ) ^ (3 / 4 : ℝ) * L < largestPrimeFactor n
  | 7 => (largestPrimeFactor (sigma 1 (n / largestPrimeFactor n)) : ℝ) ≤ 100 * L
  | _ => False
termination_by j

/-- `A₀` tests size, opposite parity, or failure of divisibility of `σ(n)` by four strictly
between the two cutoffs. -/
public theorem amicableClass_zero (n : ℕ) :
    amicableClass 0 n ↔ n ∈ amicableNumbers ∧
      (n < 10 ^ 14 ∨ n % 2 ≠ (sigma 1 n - n) % 2 ∨
        (10 ^ 14 < n ∧ (n : ℝ) < exp 300 ∧ ¬4 ∣ sigma 1 n)) := by
  rw [amicableClass.eq_def]
  simp

/-- `A₁` tests the number of distinct prime factors of an amicable member outside `A₀`. -/
public theorem amicableClass_one (n : ℕ) :
    amicableClass 1 n ↔ n ∈ amicableNumbers ∧ ¬amicableClass 0 n ∧
      4 * log (log n) < (n.primeFactors.card : ℝ) := by
  rw [amicableClass.eq_def]
  simp

/-- `A₂` tests an amicable member outside `A₀` and `A₁`. The proper prime power must exceed
`15 L(n)` and divide `n`. The abundancy bound applies only in the odd prime-power alternative
below `exp 5000`. The largest-prime square alternative has neither a parity nor a ratio test. -/
public theorem amicableClass_two (n : ℕ) :
    let pp := ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ 15 * amicableScale n < (q : ℝ) ^ k ∧ q ^ k ∣ n
    amicableClass 2 n ↔ n ∈ amicableNumbers ∧ ¬amicableClass 0 n ∧ ¬amicableClass 1 n ∧
      ((Even n ∧ exp 750 < n ∧ pp) ∨
        (Odd n ∧ exp 1500 < n ∧ pp ∧ ((n : ℝ) < exp 5000 → (sigma 1 n : ℝ) / n ≤ 2.5)) ∨
        (exp 300 < n ∧ largestPrimeFactor n ^ 2 ∣ n)) := by
  intro pp
  rw [amicableClass.eq_def]
  simp [Fin.forall_fin_succ, and_assoc, pp, (properDivisors_sum_and_abundancyIndex n).2]

/-- `A₃` requires an amicable member whose divisor sum is not divisible by four, with
neither member of its pair in an earlier class. -/
public theorem amicableClass_three (n : ℕ) :
    amicableClass 3 n ↔ n ∈ amicableNumbers ∧
      (∀ i < 3, ¬amicableClass i n ∧ ¬amicableClass i (sigma 1 n - n)) ∧ ¬4 ∣ sigma 1 n := by
  rw [amicableClass.eq_def]
  simp [Fin.forall_iff]

/-- `A₄` requires an amicable member sharing a prime factor greater than `31 L(n)` with its
partner, with neither in an earlier class. -/
public theorem amicableClass_four (n : ℕ) :
    let b := sigma 1 n - n
    amicableClass 4 n ↔ n ∈ amicableNumbers ∧
      (∀ i < 4, ¬amicableClass i n ∧ ¬amicableClass i b) ∧
      ∃ q : ℕ, q.Prime ∧ 31 * amicableScale n < q ∧ q ∣ n.gcd b := by
  intro b
  rw [amicableClass.eq_def]
  simp [Fin.forall_iff, b]

/-- `A₅` requires an amicable member whose cofactor times its partner's cofactor is at most
`n / (10 L(n))`, with neither member in an earlier class. -/
public theorem amicableClass_five (n : ℕ) :
    let b := sigma 1 n - n
    amicableClass 5 n ↔ n ∈ amicableNumbers ∧
      (∀ i < 5, ¬amicableClass i n ∧ ¬amicableClass i b) ∧
      ((n / largestPrimeFactor n : ℕ) : ℝ) * ((b / largestPrimeFactor b : ℕ) : ℝ) ≤
        (n : ℝ) / (10 * amicableScale n) := by
  intro b
  rw [amicableClass.eq_def]
  simp [Fin.forall_iff, b]

/-- `A₆` requires an amicable member whose largest prime factor exceeds `n^(3/4) L(n)`,
with neither member in an earlier class. -/
public theorem amicableClass_six (n : ℕ) :
    amicableClass 6 n ↔ n ∈ amicableNumbers ∧
      (∀ i < 6, ¬amicableClass i n ∧ ¬amicableClass i (sigma 1 n - n)) ∧
      (n : ℝ) ^ (3 / 4 : ℝ) * amicableScale n < largestPrimeFactor n := by
  rw [amicableClass.eq_def]
  simp [Fin.forall_iff]

/-- `A₇` requires an amicable member for which the largest prime factor of the divisor sum
of its cofactor is at most `100 L(n)`, with neither member in an earlier class. -/
public theorem amicableClass_seven (n : ℕ) :
    amicableClass 7 n ↔ n ∈ amicableNumbers ∧
      (∀ i < 7, ¬amicableClass i n ∧ ¬amicableClass i (sigma 1 n - n)) ∧
      (largestPrimeFactor (sigma 1 (n / largestPrimeFactor n)) : ℝ) ≤ 100 * amicableScale n := by
  rw [amicableClass.eq_def]
  simp [Fin.forall_iff]

private theorem earlier_classes {i j n : ℕ} (h : amicableClass j n) (hij : i < j) :
    ¬amicableClass i n ∧ (3 ≤ j → ¬amicableClass i (sigma 1 n - n)) := by
  rw [amicableClass.eq_def] at h
  exact h.2.1 ⟨i, hij⟩

/-- Distinct exceptional classes have no common member. -/
public theorem amicableClass_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint {n | amicableClass i n} {n | amicableClass j n} := by
  refine Set.disjoint_left.mpr fun n hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact (earlier_classes hj h).1 hi
  · exact (earlier_classes hi h).1 hj

/-- For an amicable pair `{n,b}`, if `n` is in class `j ≥ 3`, its partner `b` belongs to no
class of smaller index. -/
public theorem amicableClass_partner_exclusion {n b i j : ℕ} (hp : {n, b} ∈ amicablePairs)
    (h : amicableClass j n) (hj : 3 ≤ j) (hi : i < j) : ¬amicableClass i b := by
  rw [(amicable_partner_iff (mem_amicableNumbers_iff.mpr ⟨b, hp⟩)).mp hp]
  exact (earlier_classes h hi).2 hj

/-- Unordered amicable pairs with at least one member of class `j`. The class tests use the
cutoffs for the member being tested. -/
@[expose] public def amicablePairsWithMember (j : ℕ) : Set (Finset ℕ) :=
  {U | U ∈ amicablePairs ∧ ∃ n ∈ U, amicableClass j n}

/-- In either order, `{a,b}` qualifies precisely when it is an amicable pair and `a` or `b`
belongs to the indicated exceptional class. -/
public theorem mem_amicablePairsWithMember_iff {j a b : ℕ} :
    {a, b} ∈ amicablePairsWithMember j ↔
      {a, b} ∈ amicablePairs ∧ (amicableClass j a ∨ amicableClass j b) := by
  simp [amicablePairsWithMember]

end MathlibExt.NumberTheory
