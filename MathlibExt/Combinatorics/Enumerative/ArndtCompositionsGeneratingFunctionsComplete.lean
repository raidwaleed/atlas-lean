/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.AntiPalindromicGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions
public import MathlibExt.Combinatorics.Enumerative.ArndtLastPartBounds
public import MathlibExt.Combinatorics.Enumerative.ArndtLastPartGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.ArndtPositiveSum
public import MathlibExt.Combinatorics.Enumerative.ArndtReducedAntiPalindromic
public import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs
public import MathlibExt.Combinatorics.Enumerative.ArndtUnrestrictedGF
public import MathlibExt.Combinatorics.Enumerative.BlockArndtGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.KArndtTotalGFNeg
public import MathlibExt.Combinatorics.Enumerative.KArndtTotalGFNonneg
public import MathlibExt.Combinatorics.Enumerative.ReducedAntiPalindromicGeneratingFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Arndt compositions: generating functions, recurrences, and expected parts

We complete the formalization of the remaining theorems from Daniel F. Checa and José L. Ramírez,
*Arndt Compositions: A Generating Functions Approach*, INTEGERS 24 (2024), Article A35
(arXiv:2311.15388):

- `MetaMathlibExt.arndtCompositionCount_eq_alternating_sum_and_recurrence` (Theorem 2):
  the alternating binomial sum and bivariate linear recurrence for `a(n, m)`.
- `MetaMathlibExt.arndtCompositionCount_holonomic_recurrence` (Theorem 4):
  the holonomic recurrence `(m - n - 2 + ⌊m/2⌋) a(n + 2, m) + (m - ⌊m/2⌋) a(n + 1, m) + n a(n, m)
  = 0`.
- `MetaMathlibExt.arndtComposition_expected_parts_isEquivalent` (Theorem 5):
  the asymptotic expected number of parts `(1 / F_n) ∑ m a(n, m) ~ (3 / √5 - 1) n`.
- `MetaMathlibExt.bivariateCountGF_kArndt_nonneg` and `MetaMathlibExt.bivariateCountGF_kArndt_neg`
  (Theorem 11): the bivariate generating functions of `k`-Arndt compositions for `k ≥ 0` and
  `k < 0`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The Arndt generating function as a bivariate count series.** For a set $S$ of natural
numbers, let $a_S(n, m)$ be the number of Arndt compositions of $n$ with $m$ parts, all parts in
$S$. Then the Arndt generating function $A_S(x, y)$ equals the bivariate generating function
$\sum_{n \ge 0} \sum_{m=0}^{n} a_S(n, m) x^n y^m$ in $\mathbb{Z}[y][[x]]$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2 (definition of `A(x, y)`). -/
theorem arndtGF_eq_bivariateCountGF (S : ℕ → Prop) [DecidablePred S] :
    arndtGF S = bivariateCountGF (arndtCompositionCount S) :=
  rfl

/-- **Anti-palindromic compositions of 6 with three parts.** There are exactly eight
anti-palindromic compositions of $6$ with three parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2.1 (each class has `2^{⌊ℓ/2⌋}` members). -/
theorem antiPalindromicCompositionCount_six_three : antiPalindromicCompositionCount 6 3 = 8 := by
  decide

/-- **Reduced anti-palindromic compositions of 6 with three parts.** There are exactly four reduced
anti-palindromic compositions of $6$ with three parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2.1 (each class has `2^{⌊ℓ/2⌋}` members). -/
theorem reducedAntiPalindromicCompositionCount_six_three :
    reducedAntiPalindromicCompositionCount 6 3 = 4 := by
  decide

/-- **Anti-palindromic compositions of 6 with four parts.** There are exactly four
anti-palindromic compositions of $6$ with four parts, and exactly one reduced anti-palindromic
composition of $6$ with four parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2.1 (each class has `2^{⌊ℓ/2⌋}` members). -/
theorem antiPalindromicCompositionCount_six_four :
    antiPalindromicCompositionCount 6 4 = 4 ∧ reducedAntiPalindromicCompositionCount 6 4 = 1 := by
  decide

end

namespace arndtGeneratingFunctionsComplete

open Finset PowerSeries

private lemma count_zero (n : ℕ) :
    arndtCompositionCount (fun _ => True) n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [arndtCompositionCount]

private lemma count_one (n : ℕ) :
    arndtCompositionCount (fun _ => True) n 1 = if n = 0 then 0 else 1 := by
  cases n <;> simp [arndtCompositionCount, Nat.antidiagonalTuple_one, Fin.forall_fin_one,
    filter_singleton]

private lemma count_of_lt {n m : ℕ} (h : n < m) :
    arndtCompositionCount (fun _ => True) n m = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hs, hp, _⟩ := mem_filter.mp hc
  have hsum := sum_le_sum (s := univ) fun i _ ↦ (show 1 ≤ c i from (hp i).1)
  simp [Nat.mem_antidiagonalTuple.mp hs] at hsum
  omega

/-- The integer generating series `∑ₙ a(n, m) xⁿ` of Arndt compositions with `m` parts. -/
private noncomputable def partsSeriesZ (m : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ (arndtCompositionCount (fun _ => True) n m : ℤ)

private noncomputable def geomSeriesZ : PowerSeries ℤ :=
  mk fun _ ↦ 1

private noncomputable def altSeriesZ : PowerSeries ℤ :=
  mk fun j ↦ (-1 : ℤ) ^ j

private noncomputable def evenSeriesZ : PowerSeries ℤ :=
  mk fun j ↦ if 2 ∣ j then 1 else 0

private noncomputable def pairSeriesZ : PowerSeries ℤ :=
  mk fun s ↦ (((s - 1) / 2 : ℕ) : ℤ)

private lemma partsSeriesZ_zero : partsSeriesZ 0 = 1 := by
  ext n
  simp [partsSeriesZ, count_zero, coeff_one]

private lemma partsSeriesZ_one : partsSeriesZ 1 = X * geomSeriesZ := by
  ext n
  rcases n with _ | n <;> simp [partsSeriesZ, geomSeriesZ, count_one, coeff_succ_X_mul]

private lemma partsSeriesZ_add_two (k : ℕ) :
    partsSeriesZ (k + 2) = pairSeriesZ * partsSeriesZ k := by
  ext n
  simp only [partsSeriesZ, pairSeriesZ, coeff_mul, coeff_mk]
  have h := congrArg (fun a : ℕ ↦ (a : ℤ)) (arndtCompositionCount_add_two n k)
  simpa [Nat.cast_sum] using h

private lemma geomSeriesZ_mul : geomSeriesZ * (1 - X) = 1 := by
  ext n
  cases n <;> simp [mul_sub, geomSeriesZ, coeff_one, coeff_succ_mul_X]

private lemma altSeriesZ_mul : altSeriesZ * (1 + X) = 1 := by
  ext n
  cases n with
  | zero => simp [altSeriesZ, coeff_one]
  | succ n => simp [mul_add, altSeriesZ, coeff_one, coeff_succ_mul_X, pow_succ]

private lemma evenSeriesZ_eq : evenSeriesZ = geomSeriesZ * altSeriesZ := by
  ext n
  rw [mul_comm]
  simp only [evenSeriesZ, geomSeriesZ, altSeriesZ, coeff_mul, coeff_mk, mul_one,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      simp [show ¬ 2 ∣ 2 * k + 1 by omega, pow_succ]
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      simp [show 2 ∣ 2 * k + 1 + 1 by omega, show ¬ 2 ∣ 2 * k + 1 by omega, pow_succ]

private lemma evenSeriesZ_mul : evenSeriesZ * (1 - X ^ 2) = 1 := by
  calc
    evenSeriesZ * (1 - X ^ 2) = (geomSeriesZ * (1 - X)) * (altSeriesZ * (1 + X)) := by
      rw [evenSeriesZ_eq]
      ring
    _ = 1 := by rw [geomSeriesZ_mul, altSeriesZ_mul, mul_one]

private lemma pairSeriesZ_mul : pairSeriesZ * (1 - X ^ 2) = X ^ 3 * geomSeriesZ := by
  ext s
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow_mul']
  rcases s with _ | _ | _ | s
  · simp [pairSeriesZ]
  · simp [pairSeriesZ]
  · simp [pairSeriesZ]
  · simp only [pairSeriesZ, geomSeriesZ, coeff_mk, ite_eq_left (show 2 ≤ s + 3 by omega),
      ite_eq_left (show 3 ≤ s + 3 by omega)]
    omega

private lemma pairSeriesZ_eq : pairSeriesZ = X ^ 3 * (evenSeriesZ * geomSeriesZ) := by
  calc
    pairSeriesZ = pairSeriesZ * (evenSeriesZ * (1 - X ^ 2)) := by rw [evenSeriesZ_mul, mul_one]
    _ = evenSeriesZ * (pairSeriesZ * (1 - X ^ 2)) := by ring
    _ = evenSeriesZ * (X ^ 3 * geomSeriesZ) := by rw [pairSeriesZ_mul]
    _ = X ^ 3 * (evenSeriesZ * geomSeriesZ) := by ring

private lemma partsSeriesZ_eq (m : ℕ) :
    partsSeriesZ m = X ^ (m + m / 2) * (evenSeriesZ ^ (m / 2) * geomSeriesZ ^ (m - m / 2)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [partsSeriesZ_zero]
    | 1 => simp [partsSeriesZ_one]
    | k + 2 =>
      rw [partsSeriesZ_add_two, ih k (by omega), pairSeriesZ_eq,
        show k + 2 + (k + 2) / 2 = k + k / 2 + 3 by omega,
        show (k + 2) / 2 = k / 2 + 1 by omega,
        show k + 2 - (k / 2 + 1) = k - k / 2 + 1 by omega]
      ring

private lemma partsSeriesZ_eq_geom_alt (m : ℕ) :
    partsSeriesZ m = X ^ (m + m / 2) * (geomSeriesZ ^ m * altSeriesZ ^ (m / 2)) := by
  rw [partsSeriesZ_eq, evenSeriesZ_eq, mul_pow]
  have hm : m / 2 + (m - m / 2) = m := by omega
  calc
    X ^ (m + m / 2) * (geomSeriesZ ^ (m / 2) * altSeriesZ ^ (m / 2) * geomSeriesZ ^ (m - m / 2))
        = X ^ (m + m / 2) * (geomSeriesZ ^ (m / 2 + (m - m / 2)) * altSeriesZ ^ (m / 2)) := by
          rw [pow_add]
          ring
    _ = X ^ (m + m / 2) * (geomSeriesZ ^ m * altSeriesZ ^ (m / 2)) := by rw [hm]

private lemma sum_range_ringChoose (d j : ℕ) :
    ∑ i ∈ range (j + 1), Ring.choose ((d : ℤ) + i - 1) i = Ring.choose ((d : ℤ) + j) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih,
      show (d : ℤ) + (j + 1 : ℕ) - 1 = (d : ℤ) + j by push_cast; ring,
      show (d : ℤ) + (j + 1 : ℕ) = (d : ℤ) + j + 1 by push_cast; ring,
      Ring.choose_succ_succ]

private lemma coeff_geomSeriesZ_pow (d j : ℕ) :
    coeff j (geomSeriesZ ^ d) = Ring.choose ((d : ℤ) + j - 1) j := by
  induction d generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [coeff_one]
    · simp only [pow_zero, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_zero, zero_add]
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero]
  | succ d ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ih]
    simp only [geomSeriesZ, coeff_mk, mul_one]
    rw [sum_range_ringChoose, show ((d + 1 : ℕ) : ℤ) + j - 1 = (d : ℤ) + j by push_cast; ring]

private lemma coeff_altSeriesZ_pow (h j : ℕ) :
    coeff j (altSeriesZ ^ h) = Ring.choose ((h : ℤ) + j - 1) j * (-1 : ℤ) ^ j := by
  induction h generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [coeff_one]
    · simp only [pow_zero, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_zero, zero_add]
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero, zero_mul]
  | succ h ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ih]
    simp only [altSeriesZ, coeff_mk]
    have hterm : ∀ i ∈ range (j + 1),
        Ring.choose ((h : ℤ) + i - 1) i * (-1 : ℤ) ^ i * (-1 : ℤ) ^ (j - i) =
          Ring.choose ((h : ℤ) + i - 1) i * (-1 : ℤ) ^ j := fun i hi ↦ by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    rw [sum_congr rfl hterm, ← sum_mul, sum_range_ringChoose,
      show ((h + 1 : ℕ) : ℤ) + j - 1 = (h : ℤ) + j by push_cast; ring]

private lemma arndt_alternating_sum (n m : ℕ) :
    (arndtCompositionCount (fun _ => True) n m : ℤ) =
      if m + m / 2 ≤ n then
        ∑ ℓ ∈ range (n - m - m / 2 + 1),
          Ring.choose ((m : ℤ) + ℓ - 1) ℓ * Ring.choose ((n : ℤ) - m - ℓ - 1) (n - m - m / 2 - ℓ) *
            (-1) ^ (n - m - m / 2 - ℓ)
      else 0 := by
  have hc : (arndtCompositionCount (fun _ => True) n m : ℤ) = coeff n (partsSeriesZ m) := by
    simp [partsSeriesZ]
  rw [hc, partsSeriesZ_eq_geom_alt, coeff_X_pow_mul', Nat.sub_sub n m]
  split_ifs with hle
  · rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    dsimp only
    rw [coeff_geomSeriesZ_pow, coeff_altSeriesZ_pow, ← mul_assoc,
      show ((m / 2 : ℕ) : ℤ) + ((n - (m + m / 2) - ℓ : ℕ) : ℤ) - 1 = (n : ℤ) - m - ℓ - 1 by omega]
  · rfl

private lemma coeff_coeff_arndtGF (n m : ℕ) :
    (coeff n (arndtGF (fun _ => True))).coeff m =
      (arndtCompositionCount (fun _ => True) n m : ℤ) := by
  rw [coeff_arndtGF]
  have hsum : (∑ k ∈ range (n + 1),
      (arndtCompositionCount (fun _ => True) n k : Polynomial ℤ) * Polynomial.X ^ k).coeff m =
      ∑ k ∈ range (n + 1),
        ((arndtCompositionCount (fun _ => True) n k : Polynomial ℤ) * Polynomial.X ^ k).coeff m :=
    map_sum (Polynomial.lcoeff ℤ m) _ _
  rw [hsum]
  by_cases hmn : m ≤ n
  · rw [sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [Polynomial.coeff_X_pow, hkm.symm]
    · intro hm
      exact absurd (mem_range.mpr (by omega)) hm
  · rw [count_of_lt (by omega), Nat.cast_zero]
    refine sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≠ m := by rw [mem_range] at hk; omega
    simp [Polynomial.coeff_X_pow, hkm.symm]

private lemma arndt_recurrence (n m : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (arndtCompositionCount (fun _ => True) n m : ℤ) =
      arndtCompositionCount (fun _ => True) (n - 1) m +
        arndtCompositionCount (fun _ => True) (n - 2) m -
          arndtCompositionCount (fun _ => True) (n - 3) m +
            arndtCompositionCount (fun _ => True) (n - 3) (m - 2) := by
  let A := arndtGF (fun _ => True)
  have hmul : A - A * X ^ 1 - A * X ^ 2 + A * X ^ 3 - A * C (Polynomial.X ^ 2) * X ^ 3 =
      1 - X ^ 1 - X ^ 2 + X ^ 3 + C Polynomial.X * X ^ 1 - C Polynomial.X * X ^ 3 := by
    have h := arndtGF_univ_mul
    change A * _ = _ at h
    linear_combination h
  have hc := congrArg (fun s ↦ (coeff n s).coeff m) hmul
  have hrhs : (coeff n (1 - X ^ 1 - X ^ 2 + X ^ 3 + C Polynomial.X * X ^ 1 -
      C Polynomial.X * X ^ 3 : PowerSeries (Polynomial ℤ))).coeff m = 0 := by
    simp only [map_sub, map_add, coeff_one, coeff_X_pow, coeff_C_mul_X_pow,
      ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 1 by omega),
      ite_eq_right (show n ≠ 2 by omega)]
    split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega,
      show 1 ≠ m by omega]
  rw [hrhs] at hc
  simp only [map_sub, map_add, coeff_mul_X_pow', ite_eq_left (show 1 ≤ n by omega),
    ite_eq_left (show 2 ≤ n by omega), ite_eq_left hn, Polynomial.coeff_sub,
    Polynomial.coeff_add, coeff_mul_C, Polynomial.coeff_mul_X_pow',
    ite_eq_left hm, A, coeff_coeff_arndtGF] at hc
  omega

/-- The Euler operator `x d/dx` on `PowerSeries ℤ`. -/
private noncomputable def xD (f : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun n ↦ (n : ℤ) * coeff n f

private lemma xD_add (f g : PowerSeries ℤ) : xD (f + g) = xD f + xD g := by
  ext n
  simp [xD, mul_add]

private lemma xD_sub (f g : PowerSeries ℤ) : xD (f - g) = xD f - xD g := by
  ext n
  simp [xD, mul_sub]

private lemma xD_one : xD 1 = 0 := by
  ext n
  rcases n with _ | n <;> simp [xD, coeff_one]

private lemma xD_X_pow (k : ℕ) : xD (X ^ k) = C (k : ℤ) * X ^ k := by
  ext n
  simp only [xD, coeff_mk, coeff_C_mul_X_pow, coeff_X_pow]
  split_ifs with h <;> simp [h]

private lemma xD_mul (f g : PowerSeries ℤ) : xD (f * g) = xD f * g + f * xD g := by
  ext n
  simp only [xD, map_add, coeff_mul, coeff_mk, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hst : (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by
    have := mem_antidiagonal.mp hp
    omega
  rw [hst]
  ring

private lemma xD_geomSeriesZ : xD geomSeriesZ * (1 - X) = X * geomSeriesZ := by
  have h := congrArg xD geomSeriesZ_mul
  rw [xD_mul, xD_one, xD_sub, xD_one, show (X : PowerSeries ℤ) = X ^ 1 by simp, xD_X_pow] at h
  simp only [Nat.cast_one, map_one, one_mul, pow_one, zero_sub] at h
  linear_combination h

private lemma xD_geomSeriesZ_pow (d : ℕ) :
    xD (geomSeriesZ ^ d) * (1 - X) = C (d : ℤ) * X * geomSeriesZ ^ d := by
  induction d with
  | zero => simp [xD_one]
  | succ d ih =>
    rw [pow_succ, xD_mul]
    push_cast
    rw [map_add, map_one]
    linear_combination geomSeriesZ * ih + geomSeriesZ ^ d * xD_geomSeriesZ

private lemma xD_evenSeriesZ : xD evenSeriesZ * (1 - X ^ 2) = C 2 * X ^ 2 * evenSeriesZ := by
  have h := congrArg xD evenSeriesZ_mul
  rw [xD_mul, xD_one, xD_sub, xD_one, xD_X_pow] at h
  simp only [Nat.cast_ofNat, zero_sub] at h
  linear_combination h

private lemma xD_evenSeriesZ_pow (h : ℕ) :
    xD (evenSeriesZ ^ h) * (1 - X ^ 2) = C (2 * (h : ℤ)) * X ^ 2 * evenSeriesZ ^ h := by
  induction h with
  | zero => simp [xD_one]
  | succ h ih =>
    rw [pow_succ, xD_mul]
    push_cast
    rw [mul_add, mul_one, map_add]
    linear_combination evenSeriesZ * ih + evenSeriesZ ^ h * xD_evenSeriesZ

private lemma xD_partsSeriesZ (m : ℕ) :
    xD (partsSeriesZ m) * (1 - X ^ 2) =
      (C ((m : ℤ) + (m / 2 : ℕ)) + C ((m : ℤ) - (m / 2 : ℕ)) * X) * partsSeriesZ m := by
  set h := m / 2
  set d := m - m / 2
  have hm : partsSeriesZ m = X ^ (m + h) * (evenSeriesZ ^ h * geomSeriesZ ^ d) :=
    partsSeriesZ_eq m
  have h1 : xD (partsSeriesZ m) * (1 - X ^ 2) =
      (C ((m + h : ℕ) : ℤ) * (1 - X ^ 2) + C (2 * (h : ℤ)) * X ^ 2 +
        C (d : ℤ) * X * (1 + X)) * partsSeriesZ m := by
    rw [hm, xD_mul, xD_mul, xD_X_pow]
    linear_combination
      X ^ (m + h) * geomSeriesZ ^ d * xD_evenSeriesZ_pow h +
        X ^ (m + h) * evenSeriesZ ^ h * (1 + X) * xD_geomSeriesZ_pow d
  rw [h1]
  congr 1
  have hmh : ((m + h : ℕ) : ℤ) = (m : ℤ) + (h : ℤ) := by omega
  have hd : (d : ℤ) = (m : ℤ) - (h : ℤ) := by omega
  have hc2 : (C (2 * (h : ℤ)) : PowerSeries ℤ) = C (h : ℤ) + C (h : ℤ) := by
    rw [← map_add, two_mul]
  rw [hmh, hd, map_add, map_sub, hc2]
  ring

/-! ### Expected number of parts -/

private def totalParts (n : ℕ) : ℕ :=
  ∑ m ∈ range (n + 1), m * arndtCompositionCount (fun _ => True) n m

private lemma totalParts_eq_sum {n N : ℕ} (h : n ≤ N) :
    totalParts n = ∑ m ∈ range (N + 1), m * arndtCompositionCount (fun _ => True) n m := by
  apply sum_subset (range_mono (by omega))
  intro m _ hm
  rw [count_of_lt (by simpa using hm), mul_zero]

private lemma totalParts_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (totalParts n : ℝ) =
      (totalParts (n - 1) : ℝ) + (totalParts (n - 2) : ℝ) + 2 * (Nat.fib (n - 3) : ℝ) := by
  have hrecZ : (totalParts n : ℤ) =
      (totalParts (n - 1) : ℤ) + (totalParts (n - 2) : ℤ) +
        2 * ((∑ m ∈ range (n - 3 + 1),
          arndtCompositionCount (fun _ => True) (n - 3) m : ℕ) : ℤ) := by
    have hsplit (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
        (totalParts k : ℤ) =
          1 + ∑ m ∈ range (n - 1),
            ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) k (m + 2) : ℤ) := by
      rw [totalParts_eq_sum hkn, show n + 1 = 2 + (n - 1) by omega, sum_range_add,
        sum_range_succ, sum_range_succ, sum_range_zero, zero_add, zero_mul, zero_add, one_mul,
        count_one, ite_eq_right (show k ≠ 0 by omega), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      congr 1
      refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_comm 2 m, Nat.cast_mul]
    rw [hsplit n (by omega) le_rfl, hsplit (n - 1) (by omega) (by omega),
      hsplit (n - 2) (by omega) (by omega)]
    have h3 := hsplit (n - 3) (by omega) (by omega)
    have hsum : ∑ m ∈ range (n - 1),
        ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) n (m + 2) : ℤ) =
        ∑ m ∈ range (n - 1),
          ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) (n - 1) (m + 2) : ℤ) +
        ∑ m ∈ range (n - 1),
          ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) (n - 2) (m + 2) : ℤ) -
        ∑ m ∈ range (n - 1),
          ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) (n - 3) (m + 2) : ℤ) +
        ∑ m ∈ range (n - 1),
          ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) (n - 3) m : ℤ) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      have hr := arndt_recurrence n (m + 2) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hr
      rw [hr]
      ring
    have hshift : ∑ m ∈ range (n - 1),
        ((m + 2 : ℕ) : ℤ) * (arndtCompositionCount (fun _ => True) (n - 3) m : ℤ) =
        (totalParts (n - 3) : ℤ) +
          2 * ((∑ m ∈ range (n - 3 + 1),
            arndtCompositionCount (fun _ => True) (n - 3) m : ℕ) : ℤ) := by
      have htot : (totalParts (n - 3) : ℤ) =
          ∑ m ∈ range (n - 1),
            (m : ℤ) * (arndtCompositionCount (fun _ => True) (n - 3) m : ℤ) := by
        rw [totalParts_eq_sum (N := n - 2) (by omega), show n - 2 + 1 = n - 1 by omega,
          Nat.cast_sum]
        refine sum_congr rfl fun m _ ↦ by push_cast; rfl
      have hcnt : ((∑ m ∈ range (n - 3 + 1),
          arndtCompositionCount (fun _ => True) (n - 3) m : ℕ) : ℤ) =
          ∑ m ∈ range (n - 1), (arndtCompositionCount (fun _ => True) (n - 3) m : ℤ) := by
        rw [Nat.cast_sum]
        apply sum_subset (range_mono (by omega))
        intro m _ hm
        rw [count_of_lt (by simpa using hm), Nat.cast_zero]
      rw [htot, hcnt, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      push_cast
      ring
    linarith
  have hfib := arndtComposition_total_eq_fib.2 (n - 3) (by omega)
  rw [hfib] at hrecZ
  exact_mod_cast hrecZ

private noncomputable def approxParts (n : ℕ) : ℝ :=
  ((3 - Real.sqrt 5) / 5) * (n : ℝ) * Real.goldenRatio ^ n +
    ((3 + Real.sqrt 5) / 5) * (n : ℝ) * Real.goldenConj ^ n

private lemma approxParts_recurrence (n : ℕ) (hn : 3 ≤ n) :
    approxParts n - approxParts (n - 1) - approxParts (n - 2) = 2 * (Nat.fib (n - 3) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hψ : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
  have hφ2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ2 : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have hfib : (Nat.fib k : ℝ) = (Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5 :=
    Real.coe_fib_eq k
  have hφstep : ((3 - Real.sqrt 5) / 5) * (Real.goldenRatio ^ 2 + 2 * Real.goldenRatio) =
      2 / Real.sqrt 5 := by
    have hs : Real.sqrt 5 ≠ 0 := by positivity
    rw [hφ2, hφ]
    field_simp
    nlinarith [hsq5]
  have hψstep : ((3 + Real.sqrt 5) / 5) * (Real.goldenConj ^ 2 + 2 * Real.goldenConj) =
      -(2 / Real.sqrt 5) := by
    have hs : Real.sqrt 5 ≠ 0 := by positivity
    rw [hψ2, hψ]
    field_simp
    nlinarith [hsq5]
  simp only [Nat.add_sub_cancel, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, approxParts]
  rw [hfib]
  push_cast
  calc
    ((3 - Real.sqrt 5) / 5) * ((k : ℝ) + 3) * Real.goldenRatio ^ (k + 3) +
        ((3 + Real.sqrt 5) / 5) * ((k : ℝ) + 3) * Real.goldenConj ^ (k + 3) -
      (((3 - Real.sqrt 5) / 5) * ((k : ℝ) + 2) * Real.goldenRatio ^ (k + 2) +
        ((3 + Real.sqrt 5) / 5) * ((k : ℝ) + 2) * Real.goldenConj ^ (k + 2)) -
      (((3 - Real.sqrt 5) / 5) * ((k : ℝ) + 1) * Real.goldenRatio ^ (k + 1) +
        ((3 + Real.sqrt 5) / 5) * ((k : ℝ) + 1) * Real.goldenConj ^ (k + 1))
        = Real.goldenRatio ^ k * (((3 - Real.sqrt 5) / 5) *
            (Real.goldenRatio ^ 2 + 2 * Real.goldenRatio)) +
          Real.goldenConj ^ k * (((3 + Real.sqrt 5) / 5) *
            (Real.goldenConj ^ 2 + 2 * Real.goldenConj)) +
          ((3 - Real.sqrt 5) / 5) * ((k : ℝ) + 3) * Real.goldenRatio ^ k * Real.goldenRatio *
            (Real.goldenRatio ^ 2 - Real.goldenRatio - 1) +
          ((3 + Real.sqrt 5) / 5) * ((k : ℝ) + 3) * Real.goldenConj ^ k * Real.goldenConj *
            (Real.goldenConj ^ 2 - Real.goldenConj - 1) := by
          rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
          ring
    _ = 2 * ((Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5) := by
          rw [hφstep, hψstep, hφ2, hψ2]
          ring

private lemma diff_eq_fib_combo (k : ℕ) :
    ((totalParts (k + 2) : ℝ) - approxParts (k + 2)) =
      (((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)) *
        (Nat.fib k : ℝ) +
      ((totalParts 2 : ℝ) - approxParts 2) * (Nat.fib (k + 1) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 := totalParts_recurrence (k + 4) (by omega)
      have h2 := approxParts_recurrence (k + 4) (by omega)
      simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega] at h1 h2
      have ih1 := ih (k + 1) (by omega)
      have ih2 := ih k (by omega)
      simp only [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at ih1
      have hfib1 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      have hfib2 : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 1)
      rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega, hfib1, hfib2]
      linarith

private lemma abs_goldenConj_div_goldenRatio_lt_one :
    |Real.goldenConj / Real.goldenRatio| < 1 := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq5_gt : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hψ : |Real.goldenConj| < 1 := by
    rw [abs_lt]
    change -1 < (1 - Real.sqrt 5) / 2 ∧ (1 - Real.sqrt 5) / 2 < 1
    constructor <;> linarith
  rw [abs_div, abs_of_pos (show 0 < Real.goldenRatio by linarith),
    div_lt_one (show 0 < Real.goldenRatio by linarith)]
  linarith

/-! ### Bivariate generating functions of `k`-Arndt compositions -/

private abbrev kValid (k : ℤ) {m : ℕ} (c : Fin m → ℕ) :=
  (∀ i, 0 < c i) ∧ ∀ i j : Fin m, (i : ℕ) % 2 = 0 → (j : ℕ) = i + 1 → (c j : ℤ) + k < c i

private lemma kValid_cons (k : ℤ) {m a b : ℕ} {c : Fin m → ℕ} :
    kValid k (Fin.cons a (Fin.cons b c)) ↔
      0 < a ∧ 0 < b ∧ (b : ℤ) + k < a ∧ kValid k c := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp 0, hp (Fin.succ 0), hd 0 (Fin.succ 0) rfl rfl, fun i ↦ hp i.succ.succ, ?_⟩
    intro i j hi hj
    apply hd i.succ.succ j.succ.succ <;> simp only [Fin.val_succ] <;> omega
  · rintro ⟨ha, hb, hba, hp, hd⟩
    constructor
    · exact Fin.cases ha (Fin.cases hb hp)
    · intro i
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · intro j _ hj
        have : j = Fin.succ 0 := Fin.ext (by simpa using hj)
        simpa [this] using hba
      · simp
      · intro j
        refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun j ↦ ?_) j) j
        intro hi hj
        exact hd i j (by simp only [Fin.val_succ] at hi; omega)
          (by simp only [Fin.val_succ] at hj; omega)

private def kPairCount (k : ℤ) (s : ℕ) : ℕ :=
  min (s - 1) (((s : ℤ) - k - 1) / 2).toNat

private lemma lt_kPairCount (k : ℤ) (s j : ℕ) :
    j < kPairCount k s ↔ j + 1 < s ∧ ((j + 1 : ℕ) : ℤ) + k < (s - (j + 1) : ℕ) := by
  unfold kPairCount
  omega

private lemma kCount_pair (k : ℤ) (n m : ℕ) :
    kArndtCompositionCount k n (m + 2) =
      ∑ p ∈ antidiagonal n, kPairCount k p.1 * kArndtCompositionCount k p.2 m := by
  classical
  let tails (t : ℕ) := (Nat.antidiagonalTuple m t).filter (kValid k)
  let pieces := (antidiagonal n).sigma fun p ↦ range (kPairCount k p.1) ×ˢ tails p.2
  let join (z : Σ _ : ℕ × ℕ, ℕ × (Fin m → ℕ)) : Fin (m + 2) → ℕ :=
    Fin.cons (z.1.1 - (z.2.1 + 1)) (Fin.cons (z.2.1 + 1) z.2.2)
  let split (c : Fin (m + 2) → ℕ) : Σ _ : ℕ × ℕ, ℕ × (Fin m → ℕ) :=
    ⟨(c 0 + c (Fin.succ 0), ∑ i : Fin m, c i.succ.succ),
      c (Fin.succ 0) - 1, fun i ↦ c i.succ.succ⟩
  have mem_pieces (p : ℕ × ℕ) (j : ℕ) (c : Fin m → ℕ) :
      (⟨p, j, c⟩ : Σ _ : ℕ × ℕ, ℕ × (Fin m → ℕ)) ∈ pieces ↔
        p.1 + p.2 = n ∧ j < kPairCount k p.1 ∧ (∑ i, c i) = p.2 ∧ kValid k c := by
    simp [pieces, tails, Nat.mem_antidiagonalTuple]
  symm
  calc
    _ = pieces.card := by simp [pieces, tails, kArndtCompositionCount, kValid, card_sigma]
    _ = _ := by
      change pieces.card = ((Nat.antidiagonalTuple (m + 2) n).filter (kValid k)).card
      apply card_nbij' join split
      · rintro ⟨⟨s, t⟩, j, c⟩ hz
        obtain ⟨hst, hj, ht, hc⟩ := (mem_pieces _ _ _).mp hz
        obtain ⟨hj, hk⟩ := (lt_kPairCount k s j).mp hj
        apply mem_filter.mpr
        simp only [Nat.mem_antidiagonalTuple, join, Fin.sum_cons, kValid_cons]
        exact ⟨by dsimp at *; omega, by omega, by omega, hk, hc⟩
      · intro c hc
        obtain ⟨hs, hv⟩ := mem_filter.mp hc
        rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
        have ha := hv.1 0
        have hb := hv.1 (Fin.succ 0)
        have hba := hv.2 0 (Fin.succ 0) rfl rfl
        change 0 < c 1 at hb
        change (c 1 : ℤ) + k < c 0 at hba
        change c 0 + (c 1 + ∑ i : Fin m, c i.succ.succ) = n at hs
        apply (mem_pieces _ _ _).mpr
        refine ⟨by dsimp; omega, (lt_kPairCount _ _ _).mpr ?_, rfl, ?_⟩
        · change c 1 - 1 + 1 < c 0 + c 1 ∧ _
          dsimp [split]
          omega
        · exact ⟨fun i ↦ hv.1 i.succ.succ, fun i j hi hj ↦
            hv.2 i.succ.succ j.succ.succ (by simp; omega) (by simp; omega)⟩
      · rintro ⟨⟨s, t⟩, j, c⟩ hz
        obtain ⟨_, hj, ht, _⟩ := (mem_pieces _ _ _).mp hz
        have hj := ((lt_kPairCount k s j).mp hj).1
        simp [split, join, ht, hj.le]
      · intro c hc
        have hb := (mem_filter.mp hc).2.1 (Fin.succ 0)
        change 0 < c 1 at hb
        funext i
        refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i) i <;>
          simp [join, split] <;> omega

private lemma kCount_of_lt (k : ℤ) {n m : ℕ} (h : n < m) :
    kArndtCompositionCount k n m = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hs, hp, _⟩ := mem_filter.mp hc
  have hsum := sum_le_sum (s := univ) fun i _ ↦ (show 1 ≤ c i from hp i)
  simp [Nat.mem_antidiagonalTuple.mp hs] at hsum
  omega

private lemma kCount_zero (k : ℤ) (n : ℕ) :
    kArndtCompositionCount k n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [kArndtCompositionCount]

private lemma kCount_one (k : ℤ) (n : ℕ) :
    kArndtCompositionCount k n 1 = if n = 0 then 0 else 1 := by
  cases n <;> simp [kArndtCompositionCount, Nat.antidiagonalTuple_one, Fin.forall_fin_one,
    filter_singleton]

private noncomputable def kPairSeries (k : ℤ) : PowerSeries (Polynomial ℤ) :=
  mk fun n ↦ (kPairCount k n : Polynomial ℤ)

private noncomputable def shortBivSeries : PowerSeries (Polynomial ℤ) :=
  mk fun n ↦ if n = 0 then 1 else Polynomial.X

private lemma shortBivSeries_mul :
    shortBivSeries * (1 - X) = 1 - X + C Polynomial.X * X := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | n
  · simp [shortBivSeries]
  · rw [mul_sub, mul_one, map_sub, map_add, map_sub, coeff_one, coeff_X, coeff_C_mul, coeff_X,
      coeff_succ_mul_X]
    simp [shortBivSeries]
    ring
  · rw [mul_sub, mul_one, map_sub, map_add, map_sub, coeff_one, coeff_X, coeff_C_mul, coeff_X,
      coeff_succ_mul_X]
    simp [shortBivSeries]

private lemma kBiv_decompose (k : ℤ) :
    bivariateCountGF (kArndtCompositionCount k) =
      shortBivSeries +
        bivariateCountGF (kArndtCompositionCount k) * C (Polynomial.X ^ 2) * kPairSeries k := by
  apply PowerSeries.ext
  intro n
  rw [map_add, mul_assoc, mul_comm (C (Polynomial.X ^ 2)), ← mul_assoc, coeff_mul_C,
    coeff_bivariateCountGF, coeff_mul]
  have hpoly (t N : ℕ) (htN : t ≤ N) :
      ∑ m ∈ range (t + 1), (kArndtCompositionCount k t m : Polynomial ℤ) * Polynomial.X ^ m =
        ∑ m ∈ range (N + 1), (kArndtCompositionCount k t m : Polynomial ℤ) * Polynomial.X ^ m := by
    apply sum_subset (range_mono (by omega))
    intro m _ hm
    rw [kCount_of_lt k (by simpa using hm), Nat.cast_zero, zero_mul]
  rw [hpoly n (n + 2) (by omega), show n + 2 + 1 = 2 + (n + 1) by omega, sum_range_add,
    sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    kCount_zero, kCount_one]
  have hshort : ((if n = 0 then 1 else 0 : ℕ) : Polynomial ℤ) +
      ((if n = 0 then 0 else 1 : ℕ) : Polynomial ℤ) * Polynomial.X = coeff n shortBivSeries := by
    rcases n with _ | n <;> simp [shortBivSeries]
  rw [hshort]
  congr 1
  have htail : ∑ m ∈ range (n + 1),
      (kArndtCompositionCount k n (2 + m) : Polynomial ℤ) * Polynomial.X ^ (2 + m) =
      (∑ p ∈ antidiagonal n,
        (∑ m ∈ range (p.1 + 1),
          (kArndtCompositionCount k p.1 m : Polynomial ℤ) * Polynomial.X ^ m) *
          (kPairCount k p.2 : Polynomial ℤ)) * Polynomial.X ^ 2 := by
    rw [sum_mul]
    have hrhs : ∑ p ∈ antidiagonal n,
        (∑ m ∈ range (p.1 + 1),
          (kArndtCompositionCount k p.1 m : Polynomial ℤ) * Polynomial.X ^ m) *
          (kPairCount k p.2 : Polynomial ℤ) * Polynomial.X ^ 2 =
        ∑ p ∈ antidiagonal n, ∑ m ∈ range (n + 1),
          (kPairCount k p.2 * kArndtCompositionCount k p.1 m : Polynomial ℤ) *
            Polynomial.X ^ (2 + m) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [hpoly p.1 n (by have := mem_antidiagonal.mp hp; omega), sum_mul, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [pow_add]
      ring
    rw [hrhs, sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_comm 2 m, kCount_pair, Nat.cast_sum, sum_mul]
    rw [← Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Nat.add_comm m 2]
    push_cast
    rfl
  simpa [coeff_bivariateCountGF, kPairSeries] using htail

private lemma kPair_diff (k : ℤ) (n : ℕ) :
    (kPairCount k (n + 2) : ℤ) - kPairCount k n =
      (if k < (n : ℤ) then 1 else 0) + (if 0 < n ∧ (n : ℤ) + k < 0 then 1 else 0) := by
  unfold kPairCount
  split_ifs <;> omega

private lemma kPairSeries_mul (k : ℤ) :
    kPairSeries k * ((1 - X) * (1 - X ^ 2)) =
      if 0 ≤ k then X ^ (k.toNat + 3)
      else X ^ 2 + X ^ 3 - X ^ ((-k).toNat + 2) := by
  rw [show kPairSeries k * ((1 - X) * (1 - X ^ 2)) =
      (kPairSeries k - kPairSeries k * X ^ 2) - (kPairSeries k - kPairSeries k * X ^ 2) * X by ring]
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | _ | n
  · split_ifs <;> simp [map_sub, coeff_mul_X_pow', coeff_X_pow, kPairSeries, kPairCount]
  · split_ifs <;> simp [map_sub, coeff_succ_mul_X, coeff_mul_X_pow', coeff_X_pow,
      kPairSeries, kPairCount]
  · split_ifs with hk
    · simp only [map_sub, coeff_succ_mul_X, coeff_mul_X_pow', coeff_X_pow, kPairSeries, coeff_mk,
        show ¬ (2 : ℕ) = k.toNat + 3 by omega, ↓reduceIte, le_refl, Nat.sub_self,
        show ¬ (2 : ℕ) ≤ 1 by omega]
      have hk0 : kPairCount k 2 = 0 := by unfold kPairCount; omega
      have hk1 : kPairCount k 1 = 0 := by unfold kPairCount; omega
      have hk2 : kPairCount k 0 = 0 := by unfold kPairCount; omega
      simp [hk0, hk1, hk2]
    · simp only [map_sub, map_add, coeff_succ_mul_X, coeff_mul_X_pow', coeff_X_pow, kPairSeries,
        coeff_mk, ↓reduceIte, le_refl, Nat.sub_self, show ¬ (2 : ℕ) ≤ 1 by omega,
        show ¬ (2 : ℕ) = 3 by omega, show ¬ (2 : ℕ) = (-k).toNat + 2 by omega]
      have hk0 : kPairCount k 2 = 1 := by unfold kPairCount; omega
      have hk1 : kPairCount k 1 = 0 := by unfold kPairCount; omega
      have hk2 : kPairCount k 0 = 0 := by unfold kPairCount; omega
      simp [hk0, hk1, hk2]
  · simp only [map_sub, coeff_succ_mul_X]
    rw [coeff_mul_X_pow (kPairSeries k) 2 (n + 1), coeff_mul_X_pow (kPairSeries k) 2 n]
    simp only [kPairSeries, coeff_mk]
    have hdiff : ((kPairCount k (n + 1 + 2) : Polynomial ℤ) -
          (kPairCount k (n + 1) : Polynomial ℤ)) -
        ((kPairCount k (n + 2) : Polynomial ℤ) - (kPairCount k n : Polynomial ℤ)) =
        Polynomial.C ((kPairCount k (n + 1 + 2) : ℤ) - kPairCount k (n + 1) -
          ((kPairCount k (n + 2) : ℤ) - kPairCount k n)) := by
      simp
    rw [hdiff, kPair_diff, kPair_diff]
    split_ifs <;> simp only [map_sub, map_add, coeff_X_pow] <;> split_ifs <;> simp <;> omega

private lemma kBiv_mul (k : ℤ) :
    bivariateCountGF (kArndtCompositionCount k) *
        ((1 - X) * (1 - X ^ 2) -
          C (Polynomial.X ^ 2) * (kPairSeries k * ((1 - X) * (1 - X ^ 2)))) =
      (1 - X ^ 2) * (1 - X + C Polynomial.X * X) := by
  linear_combination
    ((1 - X) * (1 - X ^ 2)) * kBiv_decompose k + (1 - X ^ 2) * shortBivSeries_mul

end arndtGeneratingFunctionsComplete

open arndtGeneratingFunctionsComplete in
/-- **Alternating sum and recurrence for Arndt compositions.** Let $a(n, m)$ be the number of
Arndt compositions of $n$ with $m$ parts, and write $K = n - m - \lfloor m/2 \rfloor$. For all
$n, m \ge 0$: if $m + \lfloor m/2 \rfloor \le n$, then
$$a(n, m) = \sum_{\ell=0}^{K} \binom{m+\ell-1}{\ell} \binom{n-m-\ell-1}{K-\ell} (-1)^{K-\ell},$$
and otherwise $a(n, m) = 0$. Moreover, for all $n \ge 3$ and $m \ge 2$,
$a(n, m) = a(n-1, m) + a(n-2, m) - a(n-3, m) + a(n-3, m-2)$. The binomial coefficients are the
generalized ones, $\binom{r}{k} = r(r-1)\cdots(r-k+1)/k!$ for an integer $r$, so the upper
index $-1$ is allowed and $\binom{-1}{k} = (-1)^k$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 2 (`integers-2024-A35-thm-2`). -/
public theorem arndtCompositionCount_eq_alternating_sum_and_recurrence :
    (∀ n m : ℕ, (arndtCompositionCount (fun _ => True) n m : ℤ) =
      if m + m / 2 ≤ n then
        ∑ ℓ ∈ Finset.range (n - m - m / 2 + 1),
          Ring.choose ((m : ℤ) + ℓ - 1) ℓ * Ring.choose ((n : ℤ) - m - ℓ - 1) (n - m - m / 2 - ℓ) *
            (-1) ^ (n - m - m / 2 - ℓ)
      else 0) ∧
    ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
      (arndtCompositionCount (fun _ => True) n m : ℤ) =
        arndtCompositionCount (fun _ => True) (n - 1) m +
          arndtCompositionCount (fun _ => True) (n - 2) m -
            arndtCompositionCount (fun _ => True) (n - 3) m +
              arndtCompositionCount (fun _ => True) (n - 3) (m - 2) :=
  ⟨arndt_alternating_sum, arndt_recurrence⟩

open arndtGeneratingFunctionsComplete PowerSeries in
/-- **Holonomic recurrence for Arndt compositions.** Let $a(n, m)$ be the number of Arndt
compositions of $n$ with $m$ parts. For all $n, m \ge 0$,
$$(m - n - 2 + \lfloor m/2 \rfloor)\, a(n+2, m) + (m - \lfloor m/2 \rfloor)\, a(n+1, m) +
n\, a(n, m) = 0.$$

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 4 (`integers-2024-A35-thm-4`). -/
public theorem arndtCompositionCount_holonomic_recurrence (n m : ℕ) :
    ((m : ℤ) - n - 2 + (m / 2 : ℕ)) * arndtCompositionCount (fun _ => True) (n + 2) m +
        ((m : ℤ) - (m / 2 : ℕ)) * arndtCompositionCount (fun _ => True) (n + 1) m +
          (n : ℤ) * arndtCompositionCount (fun _ => True) n m = 0 := by
  have h := congrArg (coeff (R := ℤ) (n + 2)) (xD_partsSeriesZ m)
  rw [mul_sub, mul_one, add_mul, map_sub, map_add, coeff_mul_X_pow,
    coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
  simp only [xD, partsSeriesZ, coeff_mk] at h
  rw [Nat.cast_add, Nat.cast_ofNat] at h
  linarith

open arndtGeneratingFunctionsComplete Filter Asymptotics in
/-- **Expected number of parts of an Arndt composition.** Let $a(n, m)$ be the number of Arndt
compositions of $n$ with $m$ parts, and $F_n$ the $n$-th Fibonacci number ($F_0 = 0$, $F_1 = 1$).
Then
$$\frac{1}{F_n} \sum_{m=0}^{n} m\, a(n, m) \sim \left(\frac{3}{\sqrt 5} - 1\right) n
\quad (n \to \infty).$$

Since there are $F_n$ Arndt compositions of $n$ for $n \ge 1$, the left side is the expected
number of parts of a uniformly random Arndt composition of $n$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 5 (`integers-2024-A35-thm-5`). -/
public theorem arndtComposition_expected_parts_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ =>
        (∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ)) /
          (Nat.fib n : ℝ))
      (fun n : ℕ => (3 / Real.sqrt 5 - 1) * n) := by
  have hc_pos : 0 < 3 / Real.sqrt 5 - 1 := by
    have hsq5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs : 0 < Real.sqrt 5 := by positivity
    rw [sub_pos, one_lt_div hs]
    exact hsq5
  have hnz : ∀ᶠ n : ℕ in atTop, (3 / Real.sqrt 5 - 1) * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [isEquivalent_iff_tendsto_one hnz]
  -- Split into `approxParts n / (n * F_n)` and `(totalParts n - approxParts n) / (n * F_n)`.
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ n) atTop
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, Real.norm_eq_abs] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) abs_goldenConj_div_goldenRatio_lt_one
  have happrox : Tendsto (fun n : ℕ ↦ approxParts n / ((Nat.fib n : ℝ) * (n : ℝ))) atTop
      (nhds (3 / Real.sqrt 5 - 1)) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ (((3 - Real.sqrt 5) / 5) + ((3 + Real.sqrt 5) / 5) *
            (Real.goldenConj / Real.goldenRatio) ^ n) /
          ((1 - (Real.goldenConj / Real.goldenRatio) ^ n) / Real.sqrt 5))
        atTop (nhds ((((3 - Real.sqrt 5) / 5) + ((3 + Real.sqrt 5) / 5) * 0) /
          ((1 - 0) / Real.sqrt 5))) := by
      refine Tendsto.div ?_ ?_ ?_
      · exact tendsto_const_nhds.add (tendsto_const_nhds.mul hr_tendsto)
      · exact (tendsto_const_nhds.sub hr_tendsto).div_const _
      · positivity
    have hval : (((3 - Real.sqrt 5) / 5) + ((3 + Real.sqrt 5) / 5) * 0) / ((1 - 0) / Real.sqrt 5) =
        3 / Real.sqrt 5 - 1 := by
      have hs : Real.sqrt 5 ≠ 0 := by positivity
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp
      rw [hsq5]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hφ_ne : Real.goldenRatio ^ n ≠ 0 := pow_ne_zero n Real.goldenRatio_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfib : (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
      Real.coe_fib_eq n
    rw [approxParts, hfib, div_pow]
    field_simp
  have herr : Tendsto (fun n : ℕ ↦ ((totalParts n : ℝ) - approxParts n) /
      ((Nat.fib n : ℝ) * (n : ℝ))) atTop (nhds 0) := by
    let C : ℝ := |((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)| +
      |(totalParts 2 : ℝ) - approxParts 2|
    have hbound : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hfib_pos : (0 : ℝ) < Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hfib_le1 : (Nat.fib k : ℝ) ≤ Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have hfib_le2 : (Nat.fib (k + 1) : ℝ) ≤ Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_mono (by omega)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hfib_pos hn_pos), diff_eq_fib_combo k]
    have htri : |(((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)) *
          (Nat.fib k : ℝ) + ((totalParts 2 : ℝ) - approxParts 2) * (Nat.fib (k + 1) : ℝ)| ≤
        C * (Nat.fib (k + 2) : ℝ) := by
      calc
        _ ≤ |(((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)) *
              (Nat.fib k : ℝ)| +
            |((totalParts 2 : ℝ) - approxParts 2) * (Nat.fib (k + 1) : ℝ)| := abs_add_le _ _
        _ = |((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)| *
              (Nat.fib k : ℝ) +
            |(totalParts 2 : ℝ) - approxParts 2| * (Nat.fib (k + 1) : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (a := (Nat.fib k : ℝ)) (Nat.cast_nonneg _),
              abs_of_nonneg (a := (Nat.fib (k + 1) : ℝ)) (Nat.cast_nonneg _)]
        _ ≤ |((totalParts 3 : ℝ) - approxParts 3) - ((totalParts 2 : ℝ) - approxParts 2)| *
              (Nat.fib (k + 2) : ℝ) +
            |(totalParts 2 : ℝ) - approxParts 2| * (Nat.fib (k + 2) : ℝ) := by
            gcongr
        _ = C * (Nat.fib (k + 2) : ℝ) := by ring
    rw [div_le_div_iff₀ (mul_pos hfib_pos hn_pos) hn_pos]
    nlinarith
  have hsum : Tendsto (fun n : ℕ ↦ (totalParts n : ℝ) / ((Nat.fib n : ℝ) * (n : ℝ))) atTop
      (nhds (3 / Real.sqrt 5 - 1)) := by
    have h := happrox.add herr
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  have hdiv := hsum.div_const (3 / Real.sqrt 5 - 1)
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have htp : (totalParts n : ℝ) =
      ∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ) := by
    simp [totalParts]
  simp only [Pi.div_apply, htp]
  field_simp

open arndtGeneratingFunctionsComplete PowerSeries in
/-- **Generating function of $k$-Arndt compositions for $k \ge 0$.** Let $k \ge 0$ be an
integer, let $a_k(n, m)$ be the number of $k$-Arndt compositions of $n$ with $m$ parts, and let
$A_k(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} a_k(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$A_k(x, y)\,(1 - x - x^2 + x^3 - x^{3+k}y^2) = (1 - x^2)(1 - x(1 - y))$, that is,
$A_k(x, y) = (1 - x^2)(1 - x(1 - y))/(1 - x - x^2 + x^3 - x^{3+k}y^2)$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 11, case `k ≥ 0`
(`integers-2024-A35-thm-11`). -/
public theorem bivariateCountGF_kArndt_nonneg (k : ℕ) :
    bivariateCountGF (kArndtCompositionCount k) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (3 + k)) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have h := kBiv_mul (k : ℤ)
  rw [kPairSeries_mul, ite_eq_left (by omega), Int.toNat_natCast, Nat.add_comm k 3] at h
  linear_combination h

open arndtGeneratingFunctionsComplete PowerSeries in
/-- **Generating function of $k$-Arndt compositions for negative $k$.** Let $k' \ge 1$ and
$k = -k'$, let $a_k(n, m)$ be the number of $k$-Arndt compositions of $n$ with $m$ parts, and
let $A_k(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} a_k(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$A_k(x, y)\,(1 - x - x^2(1 + y^2) + x^3(1 - y^2) + y^2x^{2+k'}) = (1 - x^2)(1 - x(1 - y))$,
that is,
$A_k(x, y) = (1 - x^2)(1 - x(1 - y))/(1 - x - x^2(1 + y^2) + x^3(1 - y^2) + y^2x^{2-k})$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 11, case `k < 0`
(`integers-2024-A35-thm-11`). -/
public theorem bivariateCountGF_kArndt_neg (k' : ℕ) (hk' : 0 < k') :
    bivariateCountGF (kArndtCompositionCount (-(k' : ℤ))) *
        (1 - PowerSeries.X - PowerSeries.C (1 + Polynomial.X ^ 2) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - Polynomial.X ^ 2) * PowerSeries.X ^ 3 +
            PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (2 + k')) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have h := kBiv_mul (-(k' : ℤ))
  rw [kPairSeries_mul, ite_eq_right (by omega), neg_neg, Int.toNat_natCast,
    Nat.add_comm k' 2] at h
  have hc1 : (C (1 + Polynomial.X ^ 2) : PowerSeries (Polynomial ℤ)) =
      1 + C (Polynomial.X ^ 2) := by
    rw [map_add, map_one]
  have hc2 : (C (1 - Polynomial.X ^ 2) : PowerSeries (Polynomial ℤ)) =
      1 - C (Polynomial.X ^ 2) := by
    rw [map_sub, map_one]
  rw [hc1, hc2]
  linear_combination h

end MetaMathlibExt
