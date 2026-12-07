/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Pell
public import MathlibExt.NumberTheory.Diophantine.BisectorEquationIntZero
public import MathlibExt.NumberTheory.Diophantine.BisectorEquationPythagorean
public import MathlibExt.NumberTheory.Diophantine.NegativePellGcd
public import MathlibExt.NumberTheory.Diophantine.NegativePellRational
public import MathlibExt.NumberTheory.Diophantine.GeneralPellClasses
public import MathlibExt.NumberTheory.GeneralPellBisectors
public import MathlibExt.NumberTheory.GeneralPellBisectorsRatSolution
public import MathlibExt.NumberTheory.NegativePellDivisibility
public import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormTen
public import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormNine
public import MathlibExt.NumberTheory.GeneralPellBisectorsNegPellFDvdIff
public import MathlibExt.NumberTheory.NegativePellSequences
public import MathlibExt.NumberTheory.NegativePellEvenQuotientGcd
public import MathlibExt.NumberTheory.NegativePellAdditionFormulas
public import MathlibExt.NumberTheory.RationalBisectorParametrization
public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictlyPrimitivePow
public import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit
public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

@[expose] public section

/-! ### Retained helpers from `GeneralPellBisectorsWanted` -/

open Classical in
/-- **Vanishing of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$. Let $l_p$ be the least such $l$ when
$p \in S(d)$, and $l_p = 0$ otherwise. Then $l_p = 0$ for every natural number $p \notin S(d)$,
in particular for every $p$ that is not prime.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_of_not_mem {d : ℤ} {p : ℕ} (hp : p ∉ strictPrimitivePrimes d) :
    strictPrimitiveExponent d p = 0 := by
  simp [strictPrimitiveExponent, hp]

open Classical in
/-- **The strictly primitive exponent is attained.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. Then for every $p \in S(d)$, $l_p > 0$ and $|x^2 - d y^2| = p^{l_p}$ has a strictly
primitive integral solution.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_spec {d : ℤ} {p : ℕ} (hp : p ∈ strictPrimitivePrimes d) :
    0 < strictPrimitiveExponent d p ∧ ∃ x y : ℤ, IsCoprime x (d * y) ∧
      |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ strictPrimitiveExponent d p := by
  have hl : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [hl]
  exact Nat.find_spec hp.2

open Classical in
/-- **Minimality of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. If $p \in S(d)$ and $l > 0$ is an integer for which $|x^2 - d y^2| = p^l$ has a strictly
primitive integral solution, then $l_p \le l$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_le {d : ℤ} {p l : ℕ} (hp : p ∈ strictPrimitivePrimes d)
    (hl : 0 < l) (h : ∃ x y : ℤ, IsCoprime x (d * y) ∧ |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) :
    strictPrimitiveExponent d p ≤ l := by
  have he : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [he]
  exact Nat.find_min' hp.2 ⟨hl, h⟩

/-- **$7$ is a strictly primitive prime for $d = 2$.** The prime $7$ belongs to $S(2)$, the set of
primes $p$ for which $|x^2 - 2 y^2| = p^l$ has a strictly primitive integral solution ($x$ and
$2 y$ coprime) for some integer $l > 0$. A witness is $3^2 - 2 \cdot 1^2 = 7$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-thm-8`). -/
theorem seven_mem_strictPrimitivePrimes_two : 7 ∈ strictPrimitivePrimes 2 :=
  ⟨by decide, 1, by norm_num, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

open Classical in
/-- **The strictly primitive exponent of 7 for d = 2.** For $d = 2$ and $p = 7$, the strictly
primitive exponent $l_7$ equals $1$: the least integer $l > 0$ such that $|x^2 - 2 y^2| = 7^l$ has
an integral solution with $x$ and $2 y$ coprime exists and equals $1$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_two_seven : strictPrimitiveExponent 2 7 = 1 := by
  have hp := seven_mem_strictPrimitivePrimes_two
  have hl : strictPrimitiveExponent 2 7 = Nat.find hp.2 := by
    simp only [strictPrimitiveExponent, hp, dite_true]
  rw [hl]
  have h1 := (Nat.find_spec hp.2).1
  have h2 : Nat.find hp.2 ≤ 1 :=
    Nat.find_min' hp.2 ⟨Nat.one_pos, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩
  omega

/-! ### Theorem 3: Integer solutions of the bisector equation -/

/-- Every positive integer solution `(x, y)` of `x ^ 2 - d * y ^ 2 = -1` (with `1 < d`)
has the form `(negPellF d (2 * k + 1), negPellG d (2 * k + 1))`. -/
private theorem negPell_pos_sol_eq {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    ∀ y : ℕ, 0 < y → ∀ x : ℕ, (x : ℤ) ^ 2 - d * (y : ℤ) ^ 2 = -1 →
      ∃ k : ℕ, (x : ℤ) = negPellF d (2 * k + 1) ∧ (y : ℤ) = negPellG d (2 * k + 1) := by
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, x ^ 2 + 1 = d * y ^ 2 := by
    obtain ⟨x, y, hxy⟩ := hneg
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0] at hxy
      nlinarith only [hxy, sq_nonneg x]
    refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, x.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith
  have hfund := negPellFund_spec hex
  set X := negPellFundX d
  set Y := negPellFundY d
  have hX1 : negPellF d 1 = (X : ℤ) := by simpa using (negPell_succ d 0).1
  have hY1 : negPellG d 1 = (Y : ℤ) := by simpa using (negPell_succ d 0).2
  have hX2 : negPellF d 2 = (X : ℤ) ^ 2 + d * (Y : ℤ) ^ 2 := by
    simpa [hX1, hY1] using (negPell_addition_formulas d hneg 1 1 le_rfl).2.2.2.2.1
  have hY2 : negPellG d 2 = 2 * (X : ℤ) * (Y : ℤ) := by
    simpa [hX1, hY1] using (negPell_addition_formulas d hneg 1 1 le_rfl).2.2.2.2.2
  have hfundZ : (X : ℤ) ^ 2 - d * (Y : ℤ) ^ 2 = -1 := by
    have : (X : ℤ) ^ 2 + 1 = d * (Y : ℤ) ^ 2 := by exact_mod_cast hfund.2
    linarith
  have hYpos : 0 < Y := hfund.1
  have hXpos : 0 < X := by
    by_contra h0
    have hx0 : X = 0 := by omega
    simp only [hx0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub] at hfundZ
    have hY1' : (1 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hYpos
    have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith only [hfundZ, hY1', hdZ]
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hy x hxy
    have hnat : x ^ 2 + 1 = d * y ^ 2 := by
      zify
      linarith
    have hYle : Y ≤ y := negPellFundY_le hy ⟨x, hnat⟩
    by_cases heq : y = Y
    · refine ⟨0, ?_, ?_⟩
      · simp only [mul_zero, zero_add, hX1]
        have hx2 : x ^ 2 = X ^ 2 := by
          rw [heq] at hnat
          omega
        exact_mod_cast (Nat.pow_left_injective (by decide : 2 ≠ 0) hx2)
      · simp only [mul_zero, zero_add, hY1, heq]
    · have hYlt : Y < y := lt_of_le_of_ne hYle (Ne.symm heq)
      let U : ℤ := (X : ℤ) ^ 2 + d * (Y : ℤ) ^ 2
      let V : ℤ := 2 * (X : ℤ) * (Y : ℤ)
      have hUV : U ^ 2 - d * V ^ 2 = 1 := by
        have hsq : U ^ 2 - d * V ^ 2 = ((X : ℤ) ^ 2 - d * (Y : ℤ) ^ 2) ^ 2 := by
          dsimp only [U, V]; ring
        rw [hsq, hfundZ]; norm_num
      let x' : ℤ := (x : ℤ) * U - d * (y : ℤ) * V
      let y' : ℤ := (y : ℤ) * U - (x : ℤ) * V
      have hnorm' : x' ^ 2 - d * y' ^ 2 = -1 := by
        have hmul :
            x' ^ 2 - d * y' ^ 2 = ((x : ℤ) ^ 2 - d * (y : ℤ) ^ 2) * (U ^ 2 - d * V ^ 2) := by
          dsimp only [x', y']; ring
        rw [hmul, hxy, hUV]; norm_num
      have hYposZ : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast hYpos
      have hXposZ : (0 : ℤ) < (X : ℤ) := by exact_mod_cast hXpos
      have hyposZ : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy
      have hxnnZ : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
      have hxy_lt : (y : ℤ) * X < (x : ℤ) * Y := by
        have h1 : ((x : ℤ) * Y) ^ 2 - ((y : ℤ) * X) ^ 2 = (y : ℤ) ^ 2 - (Y : ℤ) ^ 2 := by
          linear_combination (Y : ℤ) ^ 2 * hxy - (y : ℤ) ^ 2 * hfundZ
        have h2 : (Y : ℤ) < (y : ℤ) := by exact_mod_cast hYlt
        have h3 : (0 : ℤ) < ((x : ℤ) * Y - (y : ℤ) * X) * ((x : ℤ) * Y + (y : ℤ) * X) := by
          nlinarith only [h1, h2, hYposZ]
        have h4 : (0 : ℤ) < (x : ℤ) * Y + (y : ℤ) * X := by
          nlinarith only [hxnnZ, hYposZ, hyposZ, hXposZ]
        nlinarith only [h3, h4]
      have hy'_pos : (0 : ℤ) < y' := by
        have hVpos : (0 : ℤ) < V := by dsimp only [V]; nlinarith only [hXposZ, hYposZ]
        have hUpos : (0 : ℤ) < U := by
          dsimp only [U]
          have hdnn : (0 : ℤ) ≤ d := Nat.cast_nonneg d
          nlinarith only [hXposZ, hYposZ, hdnn]
        have h1 : ((y : ℤ) * U) ^ 2 - ((x : ℤ) * V) ^ 2 = (y : ℤ) ^ 2 + V ^ 2 := by
          linear_combination (y : ℤ) ^ 2 * hUV - V ^ 2 * hxy
        have h2 : (0 : ℤ) < y' * ((y : ℤ) * U + (x : ℤ) * V) := by
          dsimp only [y']
          nlinarith only [h1, hyposZ, hVpos]
        have h3 : (0 : ℤ) < (y : ℤ) * U + (x : ℤ) * V := by
          nlinarith only [hyposZ, hUpos, hxnnZ, hVpos]
        nlinarith only [h2, h3]
      have hy'_lt : y' < (y : ℤ) := by
        have hU1 : U - 1 = 2 * (X : ℤ) ^ 2 := by dsimp only [U]; linarith
        have hdiff : (y : ℤ) - y' = 2 * (X : ℤ) * ((x : ℤ) * Y - (y : ℤ) * X) := by
          dsimp only [y', V]; linear_combination -(y : ℤ) * hU1
        nlinarith only [hdiff, hXposZ, hxy_lt]
      have hx'_nonneg : (0 : ℤ) ≤ x' := by
        by_contra! hx'_neg
        have hynat : 0 < y'.toNat := by omega
        have hxnat : (-x').toNat ^ 2 + 1 = d * y'.toNat ^ 2 := by
          zify
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          linarith [hnorm']
        have hYle' : Y ≤ y'.toNat := negPellFundY_le hynat ⟨(-x').toNat, hxnat⟩
        have hYleZ : (Y : ℤ) ≤ y' := by omega
        have hprod_le : y' * (X : ℤ) ≤ (-x') * (Y : ℤ) := by
          have h1 : ((-x') * (Y : ℤ)) ^ 2 - (y' * (X : ℤ)) ^ 2 = y' ^ 2 - (Y : ℤ) ^ 2 := by
            linear_combination (Y : ℤ) ^ 2 * hnorm' - y' ^ 2 * hfundZ
          have h2 : (0 : ℤ) ≤ ((-x') * (Y : ℤ) - y' * (X : ℤ)) *
              ((-x') * (Y : ℤ) + y' * (X : ℤ)) := by
            nlinarith only [h1, hYleZ, hYposZ]
          have h3 : (0 : ℤ) < (-x') * (Y : ℤ) + y' * (X : ℤ) := by
            nlinarith only [hx'_neg, hYposZ, hy'_pos, hXposZ]
          nlinarith only [h2, h3]
        have hy_back : (y : ℤ) = y' * U + x' * V := by
          dsimp only [x', y']
          linear_combination -(y : ℤ) * hUV
        have hU1 : U - 1 = 2 * (X : ℤ) ^ 2 := by dsimp only [U]; linarith
        have hdiff : (y : ℤ) - y' = 2 * (X : ℤ) * (y' * (X : ℤ) + x' * (Y : ℤ)) := by
          dsimp only [V] at hy_back ⊢
          linear_combination hy_back + y' * hU1
        nlinarith only [hdiff, hXposZ, hprod_le, hy'_lt]
      have hrec := ih y'.toNat (by omega) (by omega) x'.toNat (by
        rw [Int.toNat_of_nonneg hx'_nonneg, Int.toNat_of_nonneg (le_of_lt hy'_pos)]
        exact hnorm')
      obtain ⟨k, hkx, hky⟩ := hrec
      rw [Int.toNat_of_nonneg hx'_nonneg] at hkx
      rw [Int.toNat_of_nonneg (le_of_lt hy'_pos)] at hky
      refine ⟨k + 1, ?_, ?_⟩
      · have hadd := (negPell_add d (2 * k + 1) 2).1
        rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring] at hadd
        rw [hadd, ← hkx, ← hky, hX2, hY2]
        change (x : ℤ) = x' * U + d * y' * V
        dsimp only [x', y']
        linear_combination -(x : ℤ) * hUV
      · have hadd := (negPell_add d (2 * k + 1) 2).2
        rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring] at hadd
        rw [hadd, ← hkx, ← hky, hX2, hY2]
        change (y : ℤ) = x' * V + y' * U
        dsimp only [x', y']
        linear_combination -(y : ℤ) * hUV

/-- Any rational `r` satisfying `d * r^2 = n` for squarefree `d : ℕ` and `n : ℤ` is an integer. -/
private theorem rat_eq_int_of_sq_mul_squarefree {d : ℕ} (hsq : Squarefree d) {r : ℚ} {n : ℤ}
    (h : (d : ℚ) * r ^ 2 = n) : ∃ z : ℤ, (z : ℚ) = r := by
  have hden : r.den = 1 := by
    have hmul : (d : ℤ) * r.num ^ 2 = n * (r.den : ℤ) ^ 2 := by
      have hq : (d : ℚ) * (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
        have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
        have hr : r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
        rw [hr, div_pow] at h
        field_simp at h
        linarith
      exact_mod_cast hq
    have hdvd : (r.den : ℤ) ^ 2 ∣ (d : ℤ) * r.num ^ 2 := ⟨n, by linarith⟩
    have hcop1 : IsCoprime (r.den : ℤ) r.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact r.reduced
    have hdvd_d : (r.den : ℤ) ^ 2 ∣ (d : ℤ) := (hcop1.pow).dvd_of_dvd_mul_right hdvd
    have hdvd_nat : r.den * r.den ∣ d := by
      have : ((r.den * r.den : ℕ) : ℤ) ∣ (d : ℤ) := by simpa [sq] using hdvd_d
      exact Int.natCast_dvd_natCast.mp this
    exact Nat.isUnit_iff.mp (hsq r.den hdvd_nat)
  refine ⟨r.num, ?_⟩
  conv_rhs => rw [← Rat.num_div_den r]
  rw [hden, Nat.cast_one, div_one]

/-- Helper for `bisector_equation_int_solution` in the ordered case `i < j`. -/
private theorem bisector_int_ordered {d i j : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (hi : Odd i) (hj : Odd j) (hij : i < j)
    {a b c : ℤ} {a₂ b₂ : ℤ}
    (ha : |a| = negPellF d i) (hb : |b| = negPellF d j)
    (ha₂ : |a₂| = negPellG d i) (hb₂ : |b₂| = negPellG d j)
    (hc : ((b₂ + a₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((a * b₂ + a₂ * b : ℤ) : ℚ) / ((b₂ + a₂ : ℤ) : ℚ)) ∨
      ((b₂ - a₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((a * b₂ - a₂ * b : ℤ) : ℚ) / ((b₂ - a₂ : ℤ) : ℚ))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ m n : ℕ, 0 < m ∧ 0 < n ∧
          (a, b, c) = (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))) ∨
        (d = 2 ∧ ∃ n : ℕ, 0 < n ∧
          (a, b, c) = (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n)))) := by
  have hbasic := negPell_sequences_basic d hd hneg
  have hGmono : StrictMono (negPellG d) := hbasic.2.1
  have hFmono : StrictMonoOn (negPellF d) (Set.Ici 1) := hbasic.2.2.1
  obtain ⟨ki, rfl⟩ := hi
  obtain ⟨kj, rfl⟩ := hj
  let M : ℕ := kj + ki + 1
  let N : ℕ := kj - ki
  have hNpos : 0 < N := by omega
  have hNM : N < M := by omega
  have hMpos : 0 < M := by omega
  have hMpN : M + N = 2 * kj + 1 := by omega
  have hMmN : M - N = 2 * ki + 1 := by omega
  have h2M : 2 * M = (2 * kj + 1) + (2 * ki + 1) := by omega
  have h2N : 2 * N = (2 * kj + 1) - (2 * ki + 1) := by omega
  have ha_eq : a = negPellF d (2 * ki + 1) ∨ a = -negPellF d (2 * ki + 1) := by
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  have hb_eq : b = negPellF d (2 * kj + 1) ∨ b = -negPellF d (2 * kj + 1) := by
    rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  have ha₂_eq : a₂ = negPellG d (2 * ki + 1) ∨ a₂ = -negPellG d (2 * ki + 1) := by
    rcases abs_cases a₂ with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  have hb₂_eq : b₂ = negPellG d (2 * kj + 1) ∨ b₂ = -negPellG d (2 * kj + 1) := by
    rcases abs_cases b₂ with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = s * negPellF d (2 * ki + 1) := by
    rcases ha_eq with h1 | h1
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hcZ : (b₂ + a₂ ≠ 0 ∧ c * (b₂ + a₂) = a * b₂ + a₂ * b) ∨
      (b₂ - a₂ ≠ 0 ∧ c * (b₂ - a₂) = a * b₂ - a₂ * b) := by
    rcases hc with ⟨hden, heq⟩ | ⟨hden, heq⟩
    · left
      refine ⟨hden, ?_⟩
      have hdenQ : ((b₂ + a₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
      rw [eq_div_iff hdenQ] at heq
      exact_mod_cast heq
    · right
      refine ⟨hden, ?_⟩
      have hdenQ : ((b₂ - a₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
      rw [eq_div_iff hdenQ] at heq
      exact_mod_cast heq
  have hadd_ji := negPell_addition_formulas d hneg (2 * kj + 1) (2 * ki + 1) (by omega)
  have hsumdiff := negPell_sum_difference_formulas d hneg M N hNM
  have hdupM := (negPell_addition_formulas d hneg M M le_rfl).2.2.2.2.2
  have hdupN := (negPell_addition_formulas d hneg N N le_rfl).2.2.2.2.2
  rw [hMpN, hMmN] at hsumdiff
  have hadd_g : negPellF d (2 * ki + 1) * negPellG d (2 * kj + 1) +
      negPellG d (2 * ki + 1) * negPellF d (2 * kj + 1) = negPellG d (2 * M) := by
    rw [h2M, hadd_ji.2.1]; ring
  have hsub_g : negPellF d (2 * kj + 1) * negPellG d (2 * ki + 1) -
      negPellG d (2 * kj + 1) * negPellF d (2 * ki + 1) = negPellG d (2 * N) := by
    have hodd : (-1 : ℤ) ^ (2 * ki + 1 + 1) = 1 := by
      rw [show 2 * ki + 1 + 1 = 2 * (ki + 1) by ring, pow_mul]; norm_num
    have h1 := hadd_ji.2.2.2.1
    rw [hodd, one_mul, ← h2N] at h1
    exact h1.symm
  have hGM_pos : 0 < negPellG d M := by
    rw [← (negPellF_zero_negPellG_zero d).2]; exact hGmono hMpos
  have hGN_pos : 0 < negPellG d N := by
    rw [← (negPellF_zero_negPellG_zero d).2]; exact hGmono hNpos
  have hGN_lt_GM : negPellG d N < negPellG d M := hGmono hNM
  have hFN_lt_FM : negPellF d N < negPellF d M :=
    hFmono (Set.mem_Ici.mpr hNpos) (Set.mem_Ici.mpr hMpos) hNM
  have hFN_pos : 0 < negPellF d N := by
    have hF1 : 0 < negPellF d 1 := by
      have h1X : negPellF d 1 = (negPellFundX d : ℤ) := by simpa using (negPell_succ d 0).1
      have h1 := hbasic.1 1
      have hG1 : 0 < negPellG d 1 := by
        rw [← (negPellF_zero_negPellG_zero d).2]; exact hGmono Nat.one_pos
      have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
      have hsq : (0 : ℤ) < negPellF d 1 ^ 2 := by nlinarith only [h1, hG1, hdZ]
      rw [h1X] at hsq ⊢
      have hnn : (0 : ℤ) ≤ (negPellFundX d : ℤ) := Nat.cast_nonneg _
      nlinarith only [hsq, hnn]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hNpos) with h1 | h1
    · rw [← h1]; exact hF1
    · exact hF1.trans (hFmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hNpos) h1)
  have hFM_pos : 0 < negPellF d M := hFN_pos.trans hFN_lt_FM
  have hno_ratio : ∀ A B : ℤ, 0 < A → A < B → ∀ t : ℤ, (t = 1 ∨ t = -1) → c * B ≠ t * A := by
    intro A B hA hAB t ht heq
    have habs : |c| * B = A := by
      have := congrArg abs heq
      rw [abs_mul, abs_mul, abs_of_pos (hA.trans hAB), abs_of_pos hA] at this
      have ht1 : |t| = 1 := by rcases ht with rfl | rfl <;> simp
      rw [ht1, one_mul] at this
      exact this
    have hc1 : 1 ≤ |c| := by
      have : |c| ≠ 0 := fun h0 => by rw [h0, zero_mul] at habs; omega
      have := abs_nonneg c
      omega
    nlinarith only [habs, hc1, hAB, hA]
  have hno_diff : ∀ t : ℤ, t = 1 ∨ t = -1 →
      c * (negPellG d (2 * kj + 1) - negPellG d (2 * ki + 1)) ≠ t * negPellG d (2 * N) := by
    intro t ht heq
    rw [hdupN, hsumdiff.2.2.2] at heq
    split_ifs at heq with hNe
    · refine hno_ratio (negPellF d N) (negPellF d M) hFN_pos hFN_lt_FM t ht ?_
      have h2g : 2 * negPellG d N ≠ 0 := by omega
      apply mul_right_cancel₀ h2g
      linear_combination heq
    · refine hno_ratio (negPellG d N) (negPellG d M) hGN_pos hGN_lt_GM t ht ?_
      have h2f : 2 * negPellF d N ≠ 0 := by omega
      apply mul_right_cancel₀ h2f
      linear_combination heq
  have hno_sum : ∀ t : ℤ, t = 1 ∨ t = -1 →
      c * (negPellG d (2 * kj + 1) + negPellG d (2 * ki + 1)) ≠ t * negPellG d (2 * N) := by
    intro t ht heq
    rw [hdupN, hsumdiff.2.2.1] at heq
    split_ifs at heq with hNe
    · refine hno_ratio (negPellG d N) (negPellG d M) hGN_pos hGN_lt_GM t ht ?_
      have h2f : 2 * negPellF d N ≠ 0 := by omega
      apply mul_right_cancel₀ h2f
      linear_combination heq
    · refine hno_ratio (negPellF d N) (negPellF d M) hFN_pos hFN_lt_FM t ht ?_
      have h2g : 2 * negPellG d N ≠ 0 := by omega
      apply mul_right_cancel₀ h2g
      linear_combination heq
  have hcase_same :
      b = s * negPellF d (2 * kj + 1) →
      c * (negPellG d (2 * kj + 1) + negPellG d (2 * ki + 1)) = s * negPellG d (2 * M) →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (a, b, c) = (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
          s * negPellF d ((2 * m - 1) * (2 * n + 1)),
          s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1))) := by
    intro hsb heq
    rw [hdupM, hsumdiff.2.2.1] at heq
    split_ifs at heq with hNe
    · have hcF : c * negPellF d N = s * negPellF d M := by
        have h2g : 2 * negPellG d M ≠ 0 := by omega
        apply mul_right_cancel₀ h2g
        linear_combination heq
      have hdvd : negPellF d N ∣ negPellF d M := by
        have h1 : negPellF d N ∣ s * negPellF d M := ⟨c, by linarith⟩
        rcases hs with rfl | rfl
        · simpa using h1
        · simpa using h1.neg_right
      rcases (negPellF_dvd_iff d hd hneg M N hNpos (le_of_lt hNM)).mp hdvd with
        ⟨_, hN1⟩ | ⟨hNMdvd, _⟩
      · omega
      · obtain ⟨q, hq⟩ := hNMdvd
        have hMeven : M % 2 = 0 := by
          rw [hq, Nat.mul_mod, hNe, zero_mul, Nat.zero_mod]
        omega
    · have hcG : c * negPellG d N = s * negPellG d M := by
        have h2f : 2 * negPellF d M ≠ 0 := by omega
        apply mul_right_cancel₀ h2f
        linear_combination heq
      have hdvd : negPellG d N ∣ negPellG d M := by
        have h1 : negPellG d N ∣ s * negPellG d M := ⟨c, by linarith⟩
        rcases hs with rfl | rfl
        · simpa using h1
        · simpa using h1.neg_right
      have hNMdvd : N ∣ M := (negPellG_dvd_iff d hd hneg M N hNpos (le_of_lt hNM)).mp hdvd
      obtain ⟨q, hq⟩ := hNMdvd
      have hq_even : q % 2 = 0 := by
        have hNodd : N % 2 = 1 := by omega
        have hMeven : M % 2 = 0 := by omega
        have hmul : (N * q) % 2 = 0 := by omega
        rw [Nat.mul_mod, hNodd, one_mul, Nat.mod_mod] at hmul
        exact hmul
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      refine ⟨(N + 1) / 2, q / 2, by omega, by omega, ?_⟩
      have h2m1 : 2 * ((N + 1) / 2) - 1 = N := by omega
      have h2n : 2 * (q / 2) = q := by omega
      have hi_eq : (2 * ((N + 1) / 2) - 1) * (2 * (q / 2) - 1) = 2 * ki + 1 := by
        rw [h2m1, h2n]
        have : N * (q - 1) = N * q - N := by simpa using Nat.mul_sub_left_distrib N q 1
        omega
      have hj_eq : (2 * ((N + 1) / 2) - 1) * (2 * (q / 2) + 1) = 2 * kj + 1 := by
        rw [h2m1, h2n]
        have : N * (q + 1) = N * q + N := by ring
        omega
      have hM_eq : (2 * ((N + 1) / 2) - 1) * (2 * (q / 2)) = M := by
        rw [h2m1, h2n, ← hq]
      rw [hi_eq, hj_eq, hM_eq, h2m1]
      have hc_eq : c = s * (negPellG d M / negPellG d N) := by
        have hdiv : negPellG d M / negPellG d N * negPellG d N = negPellG d M :=
          Int.ediv_mul_cancel hdvd
        have hGN0 : negPellG d N ≠ 0 := by omega
        apply mul_right_cancel₀ hGN0
        rw [hcG, mul_assoc, hdiv]
      exact Prod.ext hsa (Prod.ext hsb hc_eq)
  have hcase_opp :
      b = -(s * negPellF d (2 * kj + 1)) →
      c * (negPellG d (2 * kj + 1) - negPellG d (2 * ki + 1)) = s * negPellG d (2 * M) →
      d = 2 ∧ ∃ n : ℕ, 0 < n ∧
        (a, b, c) = (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
          s * negPellF 2 (2 * n)) := by
    intro hsb heq
    rw [hdupM, hsumdiff.2.2.2] at heq
    split_ifs at heq with hNe
    · have hcG : c * negPellG d N = s * negPellG d M := by
        have h2f : 2 * negPellF d M ≠ 0 := by omega
        apply mul_right_cancel₀ h2f
        linear_combination heq
      have hdvd : negPellG d N ∣ negPellG d M := by
        have h1 : negPellG d N ∣ s * negPellG d M := ⟨c, by linarith⟩
        rcases hs with rfl | rfl
        · simpa using h1
        · simpa using h1.neg_right
      have hNMdvd : N ∣ M := (negPellG_dvd_iff d hd hneg M N hNpos (le_of_lt hNM)).mp hdvd
      obtain ⟨q, hq⟩ := hNMdvd
      have hMeven : M % 2 = 0 := by
        rw [hq, Nat.mul_mod, hNe, zero_mul, Nat.zero_mod]
      omega
    · have hcF : c * negPellF d N = s * negPellF d M := by
        have h2g : 2 * negPellG d M ≠ 0 := by omega
        apply mul_right_cancel₀ h2g
        linear_combination heq
      have hdvd : negPellF d N ∣ negPellF d M := by
        have h1 : negPellF d N ∣ s * negPellF d M := ⟨c, by linarith⟩
        rcases hs with rfl | rfl
        · simpa using h1
        · simpa using h1.neg_right
      rcases (negPellF_dvd_iff d hd hneg M N hNpos (le_of_lt hNM)).mp hdvd with
        ⟨hd2, hN1⟩ | ⟨hNMdvd, hoddq⟩
      · subst hd2
        have hMeven : M % 2 = 0 := by omega
        refine ⟨rfl, M / 2, by omega, ?_⟩
        have h2n : 2 * (M / 2) = M := by omega
        have hi_eq : 2 * (M / 2) - 1 = 2 * ki + 1 := by omega
        have hj_eq : 2 * (M / 2) + 1 = 2 * kj + 1 := by omega
        rw [hi_eq, hj_eq, h2n]
        have hc_eq : c = s * negPellF 2 M := by
          rw [hN1, negPellF_two_one.1, mul_one] at hcF
          exact hcF
        exact Prod.ext hsa (Prod.ext hsb hc_eq)
      · obtain ⟨q, hq⟩ := hNMdvd
        have hqodd : Odd q := by
          rw [hq, Nat.mul_div_cancel_left _ hNpos] at hoddq
          exact hoddq
        obtain ⟨k1, hk1⟩ := hqodd
        have hNodd : N % 2 = 1 := by omega
        have hModd : M % 2 = 1 := by
          rw [hq, Nat.mul_mod, hNodd, one_mul, Nat.mod_mod]
          omega
        omega
  have hb_s : b = s * negPellF d (2 * kj + 1) ∨ b = -(s * negPellF d (2 * kj + 1)) := by
    rcases hs with rfl | rfl <;> rcases hb_eq with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  -- Reduce to four sign-reduced cases by eliminating `a₂` and `b₂`.
  have hrel :
      (b = s * negPellF d (2 * kj + 1) ∧
        (c * (negPellG d (2 * kj + 1) + negPellG d (2 * ki + 1)) = s * negPellG d (2 * M) ∨
          c * (negPellG d (2 * kj + 1) - negPellG d (2 * ki + 1)) = (-s) * negPellG d (2 * N) ∨
          c * (negPellG d (2 * kj + 1) - negPellG d (2 * ki + 1)) = s * negPellG d (2 * N))) ∨
      (b = -(s * negPellF d (2 * kj + 1)) ∧
        (c * (negPellG d (2 * kj + 1) - negPellG d (2 * ki + 1)) = s * negPellG d (2 * M) ∨
          c * (negPellG d (2 * kj + 1) + negPellG d (2 * ki + 1)) = (-s) * negPellG d (2 * N) ∨
          c * (negPellG d (2 * kj + 1) + negPellG d (2 * ki + 1)) = s * negPellG d (2 * N))) := by
    rcases hb_s with hsb | hsb
    · left
      refine ⟨hsb, ?_⟩
      rcases ha₂_eq with ha2 | ha2 <;> rcases hb₂_eq with hb2 | hb2 <;>
        rcases hcZ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> rw [hsa, hsb, ha2, hb2] at heq
      · exact Or.inl (by linear_combination heq + s * hadd_g)
      · exact Or.inr (Or.inl (by linear_combination heq - s * hsub_g))
      · exact Or.inr (Or.inl (by linear_combination -heq - s * hsub_g))
      · exact Or.inl (by linear_combination -heq + s * hadd_g)
      · exact Or.inr (Or.inl (by linear_combination heq - s * hsub_g))
      · exact Or.inl (by linear_combination heq + s * hadd_g)
      · exact Or.inl (by linear_combination -heq + s * hadd_g)
      · exact Or.inr (Or.inl (by linear_combination -heq - s * hsub_g))
    · right
      refine ⟨hsb, ?_⟩
      rcases ha₂_eq with ha2 | ha2 <;> rcases hb₂_eq with hb2 | hb2 <;>
        rcases hcZ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> rw [hsa, hsb, ha2, hb2] at heq
      · exact Or.inr (Or.inl (by linear_combination heq - s * hsub_g))
      · exact Or.inl (by linear_combination heq + s * hadd_g)
      · exact Or.inl (by linear_combination -heq + s * hadd_g)
      · exact Or.inr (Or.inl (by linear_combination -heq - s * hsub_g))
      · exact Or.inl (by linear_combination heq + s * hadd_g)
      · exact Or.inr (Or.inl (by linear_combination heq - s * hsub_g))
      · exact Or.inr (Or.inl (by linear_combination -heq - s * hsub_g))
      · exact Or.inl (by linear_combination -heq + s * hadd_g)
  refine ⟨s, hs, ?_⟩
  rcases hrel with ⟨hsb, h1 | h2 | h3⟩ | ⟨hsb, h1 | h2 | h3⟩
  · exact Or.inl (hcase_same hsb h1)
  · exact absurd h2 (hno_diff (-s) (by rcases hs with rfl | rfl <;> simp))
  · exact absurd h3 (hno_diff s hs)
  · exact Or.inr (hcase_opp hsb h1)
  · exact absurd h2 (hno_sum (-s) (by rcases hs with rfl | rfl <;> simp))
  · exact absurd h3 (hno_sum s hs)

/-- **Integer solutions of the bisector equation.** For a natural number $d > 1$ such that
$x^2 - d y^2 = -1$ has an integer solution, let $(X, Y)$ be its solution in positive integers
with $Y$ least, and define integers $f^{(d)}_k$ and $g^{(d)}_k$ by
$f^{(d)}_k + g^{(d)}_k \sqrt{d} = (X + Y \sqrt{d})^k$ for natural numbers $k$. Let $a, b, c$ be
integers with $|a| \ne |b|$ and
$$(a - c)^2 (b^2 + 1) = (b - c)^2 (a^2 + 1).$$
Then there is $s \in \{1, -1\}$ such that one of the following holds: there are a square-free
natural number $d > 1$ for which $x^2 - d y^2 = -1$ has an integer solution and natural numbers
$m, n > 0$ such that $(a, b, c)$ or $(b, a, c)$ equals
$$s \left(f^{(d)}_{(2m-1)(2n-1)}, \ f^{(d)}_{(2m-1)(2n+1)}, \
g^{(d)}_{(2m-1) 2n} / g^{(d)}_{2m-1}\right);$$
or there is a natural number $n > 0$ such that $(a, b, c)$ or $(b, a, c)$ equals
$$s \left(f^{(2)}_{2n-1}, \ -f^{(2)}_{2n+1}, \ f^{(2)}_{2n}\right).$$

Here $g^{(d)}_{(2m-1) 2n} / g^{(d)}_{2m-1}$ is the integer quotient; the division is exact.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 3 (`integers-2024-A111-thm-3`). -/
public theorem bisector_equation_int_solution (a b c : ℤ) (hab : |a| ≠ |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ d m n : ℕ, 1 < d ∧ Squarefree d ∧ (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧ 0 < m ∧
          0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))
          (a, b, c) = t ∨ (b, a, c) = t) ∨
        ∃ n : ℕ, 0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n))
          (a, b, c) = t ∨ (b, a, c) = t) := by
  have ha0 : a ≠ 0 := fun h0 => hab (bisector_equation_int_zero a b c (Or.inl h0) h)
  have hb0 : b ≠ 0 := fun h0 => hab (bisector_equation_int_zero a b c (Or.inr h0) h)
  have habQ : |(a : ℚ)| ≠ |(b : ℚ)| := by
    intro heq
    exact hab (by exact_mod_cast heq)
  have hQ : ((a : ℚ) - c) ^ 2 * ((b : ℚ) ^ 2 + 1) = ((b : ℚ) - c) ^ 2 * ((a : ℚ) ^ 2 + 1) := by
    exact_mod_cast h
  obtain ⟨d, hd0, hsq, a₂Q, b₂Q, haQ, hbQ, hcQ⟩ := bisector_equation_rat_solution a b c habQ hQ
  obtain ⟨a₂, rfl⟩ := rat_eq_int_of_sq_mul_squarefree hsq (r := a₂Q) (n := a ^ 2 + 1)
    (by push_cast; linarith)
  obtain ⟨b₂, rfl⟩ := rat_eq_int_of_sq_mul_squarefree hsq (r := b₂Q) (n := b ^ 2 + 1)
    (by push_cast; linarith)
  have haZ : a ^ 2 - (d : ℤ) * a₂ ^ 2 = -1 := by exact_mod_cast haQ
  have hbZ : b ^ 2 - (d : ℤ) * b₂ ^ 2 = -1 := by exact_mod_cast hbQ
  have hd1 : 1 < d := by
    by_contra! hle
    have hd_eq : d = 1 := by omega
    rw [hd_eq] at haZ
    have : (a₂ - a) * (a₂ + a) = 1 := by push_cast at haZ; linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hneg : ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1 := ⟨a, a₂, haZ⟩
  have ha₂0 : a₂ ≠ 0 := by intro h0; rw [h0] at haZ; nlinarith only [haZ, sq_nonneg a]
  have hb₂0 : b₂ ≠ 0 := by intro h0; rw [h0] at hbZ; nlinarith only [hbZ, sq_nonneg b]
  obtain ⟨ki, hkiF, hkiG⟩ := negPell_pos_sol_eq hd1 hneg a₂.natAbs (Int.natAbs_pos.mpr ha₂0)
    a.natAbs (by rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]; exact haZ)
  obtain ⟨kj, hkjF, hkjG⟩ := negPell_pos_sol_eq hd1 hneg b₂.natAbs (Int.natAbs_pos.mpr hb₂0)
    b.natAbs (by rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]; exact hbZ)
  rw [Int.natCast_natAbs] at hkiF hkiG hkjF hkjG
  have hne : ki ≠ kj := by
    intro heq
    rw [heq] at hkiF
    exact hab (hkiF.trans hkjF.symm)
  have hcZ : ((b₂ + a₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((a * b₂ + a₂ * b : ℤ) : ℚ) / ((b₂ + a₂ : ℤ) : ℚ)) ∨
      ((b₂ - a₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((a * b₂ - a₂ * b : ℤ) : ℚ) / ((b₂ - a₂ : ℤ) : ℚ)) := by
    rcases hcQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨by exact_mod_cast h1, by push_cast; exact h2⟩
    · right
      refine ⟨by exact_mod_cast h1, by push_cast; exact h2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨s, hs, hres⟩ := bisector_int_ordered hd1 hneg ⟨ki, rfl⟩ ⟨kj, rfl⟩ (by omega)
      hkiF hkjF hkiG hkjG hcZ
    refine ⟨s, hs, ?_⟩
    rcases hres with ⟨m, n, hm, hn, heq⟩ | ⟨rfl, n, hn, heq⟩
    · exact Or.inl ⟨d, m, n, hd1, hsq, hneg, hm, hn, Or.inl heq⟩
    · exact Or.inr ⟨n, hn, Or.inl heq⟩
  · have hcZ' : ((a₂ + b₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((b * a₂ + b₂ * a : ℤ) : ℚ) / ((a₂ + b₂ : ℤ) : ℚ)) ∨
        ((a₂ - b₂ : ℤ) ≠ 0 ∧ (c : ℚ) = ((b * a₂ - b₂ * a : ℤ) : ℚ) / ((a₂ - b₂ : ℤ) : ℚ)) := by
      rcases hcZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨by omega, ?_⟩
        rw [h2]; push_cast; congr 1 <;> ring
      · right
        refine ⟨by omega, ?_⟩
        rw [h2]; push_cast
        have h1Q : (b₂ : ℚ) - a₂ ≠ 0 := by exact_mod_cast h1
        have h2Q : (a₂ : ℚ) - b₂ ≠ 0 := by intro h0; apply h1Q; linarith
        field_simp; ring
    obtain ⟨s, hs, hres⟩ := bisector_int_ordered hd1 hneg ⟨kj, rfl⟩ ⟨ki, rfl⟩ (by omega)
      hkjF hkiF hkjG hkiG hcZ'
    refine ⟨s, hs, ?_⟩
    rcases hres with ⟨m, n, hm, hn, heq⟩ | ⟨rfl, n, hn, heq⟩
    · exact Or.inl ⟨d, m, n, hd1, hsq, hneg, hm, hn, Or.inr heq⟩
    · exact Or.inr ⟨n, hn, Or.inr heq⟩

/-! ### Theorems 8(a) and 8(b): Strictly primitive primes and splitting primes -/

open UniqueFactorizationMonoid in
private theorem ncard_primesOver_eq_two_iff_sign' (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2 ↔
      NumberField.quadraticSplittingSign K p = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) =
      ((normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset : Set _) := by
    ext P
    simp only [Ideal.primesOver, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset]
    constructor
    · rintro ⟨hP, hlo⟩
      have hle : Ideal.span {(p : integralClosure ℤ K)} ≤ P := by
        rw [← hmap, Ideal.map_le_iff_le_comap]
        exact hlo.over.le
      have hne' : Ideal.span {(p : integralClosure ℤ K)} ≠ 0 := fun h0 =>
        (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.span_singleton_eq_bot.mp h0)
      have hdvd : P ∣ Ideal.span {(p : integralClosure ℤ K)} := Ideal.dvd_iff_le.mpr hle
      have hPne : P ≠ 0 := fun h0 => by
        have hcom := hlo.over
        rw [h0, Ideal.under_def, Ideal.zero_eq_bot, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective ℤ (integralClosure ℤ K))] at hcom
        exact hne hcom
      have hPprime : Prime P := Ideal.prime_of_isPrime hPne hP
      obtain ⟨Q, hQmem, hQass⟩ := exists_mem_normalizedFactors_of_dvd hne' hPprime.irreducible hdvd
      rwa [← associated_iff_eq.mp hQass] at hQmem
    · intro hmem
      have hPprime : Prime P := prime_of_normalized_factor P hmem
      have hPisPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
      have hdvd : P ∣ Ideal.span {(p : integralClosure ℤ K)} := dvd_of_mem_normalizedFactors hmem
      have hle : Ideal.span {(p : ℤ)} ≤ P.comap (algebraMap ℤ (integralClosure ℤ K)) := by
        rw [← Ideal.map_le_iff_le_comap, hmap]
        exact Ideal.dvd_iff_le.mp hdvd
      have hcom : Ideal.span {(p : ℤ)} = P.comap (algebraMap ℤ (integralClosure ℤ K)) :=
        (Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
          (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) hle)
      exact ⟨hPisPrime, ⟨hcom⟩⟩
  rw [hset, Set.ncard_coe_finset]
  rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · have hsign : NumberField.quadraticSplittingSign K p = 1 :=
      (NumberField.quadraticSplittingSign_eq_one_iff hK hp).mpr ⟨P, Q, hPQ, hF⟩
    rw [hF, hsign]
    simp [hPQ]
  · have hsign : NumberField.quadraticSplittingSign K p = -1 :=
      (NumberField.quadraticSplittingSign_eq_neg_one_iff hK hp).mpr ⟨P, hF⟩
    rw [hF, hsign]
    simp
  · have hsign : NumberField.quadraticSplittingSign K p = 0 :=
      (NumberField.quadraticSplittingSign_eq_zero_iff hK hp).mpr ⟨P, hF⟩
    rw [hF, hsign]
    simp

private theorem not_mem_range_rat_of_sq_eq {d : ℤ} (hd : 1 < d) (hsq : Squarefree d)
    {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ^ 2 = d) (q : ℚ) :
    (q : K) ≠ s := by
  intro hqs
  have hq2 : q ^ 2 = (d : ℚ) := by
    have : ((q ^ 2 : ℚ) : K) = ((d : ℚ) : K) := by
      push_cast
      rw [hqs, hs]
    exact_mod_cast this
  obtain ⟨z, hz⟩ := rat_eq_int_of_sq_mul_squarefree (d := d.toNat)
    (by
      have h1 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      rw [← h1] at hsq
      exact Int.squarefree_natCast.mp hsq)
    (r := q) (n := d * d) (by
      have h1 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have h2 : ((d.toNat : ℕ) : ℚ) = (d : ℚ) := by exact_mod_cast h1
      rw [h2, hq2]; push_cast; ring)
  have hz2 : z * z = d := by
    have : ((z * z : ℤ) : ℚ) = (d : ℚ) := by push_cast; rw [hz, ← sq, hq2]
    exact_mod_cast this
  have hunit : IsUnit z := hsq z ⟨1, by linarith⟩
  rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> omega

private theorem norm_add_mul_sq_eq {d : ℤ} (hd : 1 < d) (hsq : Squarefree d)
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {s : K} (hs : s ^ 2 = d) (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + (b : K) * s) = a ^ 2 - (d : ℚ) * b ^ 2 := by
  have hns : s ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    exact not_mem_range_rat_of_sq_eq hd hsq hs q (by simpa using hq)
  have hlin : LinearIndependent ℚ ![ (1 : K), s ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 0 : K) + (g 1 : K) * s = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1K : (g 1 : K) ≠ 0 := by exact_mod_cast h1
      have hseq : s = ((-g 0 / g 1 : ℚ) : K) := by
        push_cast
        apply mul_left_cancel₀ h1K
        rw [mul_div_cancel₀ _ h1K]
        linear_combination hg'
      exact hns ⟨-g 0 / g 1, by simpa using hseq.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg'
      exact_mod_cast hg'
    intro i; fin_cases i <;> assumption
  let B : Module.Basis (Fin 2) ℚ K := basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hK])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = s := by simp [B]
  let z : K := (a : K) + (b : K) * s
  have hz0 : z * B 0 = a • B 0 + b • B 1 := by
    simp [z, hB0, hB1, Rat.smul_def]
  have hz1 : z * B 1 = ((d : ℚ) * b) • B 0 + a • B 1 := by
    simp only [z, hB0, hB1, Rat.smul_def, mul_one, add_mul, mul_assoc, ← sq, hs]
    push_cast; ring
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix B z 0 0 = a := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hz0]; simp
  have h10 : Algebra.leftMulMatrix B z 1 0 = b := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hz0]; simp
  have h01 : Algebra.leftMulMatrix B z 0 1 = (d : ℚ) * b := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hz1]; simp
  have h11 : Algebra.leftMulMatrix B z 1 1 = a := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hz1]; simp
  rw [h00, h10, h01, h11]
  ring

private theorem adjoin_sq_iff {d : ℤ} {K : Type*} [Field K] [CharZero K]
    {s : K} (hs : s ^ 2 = d) (x : K) :
    x ∈ Algebra.adjoin ℤ {s} ↔ ∃ a b : ℤ, x = (a : K) + (b : K) * s := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact ⟨0, 1, by simp [Set.mem_singleton_iff.mp hy]⟩
    · intro r
      exact ⟨r, 0, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; push_cast; ring⟩
    · rintro _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
      refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
      rw [h₁, h₂]; push_cast
      calc ((a₁ : K) + (b₁ : K) * s) * ((a₂ : K) + (b₂ : K) * s)
          = (a₁ : K) * a₂ + (b₁ : K) * b₂ * s ^ 2 + ((a₁ : K) * b₂ + (b₁ : K) * a₂) * s := by
            ring
        _ = _ := by rw [hs]; ring
  · rintro ⟨a, b, rfl⟩
    have ha : (a : K) ∈ Algebra.adjoin ℤ {s} := by simp
    have hb : (b : K) ∈ Algebra.adjoin ℤ {s} := by simp
    have hs' : s ∈ Algebra.adjoin ℤ {s} := Algebra.subset_adjoin (Set.mem_singleton s)
    exact add_mem ha (mul_mem hb hs')

open scoped nonZeroDivisors in
private theorem mem_strictPrimitivePrimes_of_split {d : ℤ} (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) {p : ℕ} (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  have hsign : NumberField.quadraticSplittingSign K p = 1 :=
    (ncard_primesOver_eq_two_iff_sign' K hK hp).mp hsplit
  have hkron : kroneckerSym (NumberField.discr K) p = 1 := by
    rw [← NumberField.quadraticSplittingSign_eq_kroneckerSym_discr hK hp]
    exact hsign
  obtain ⟨P, Q, hPQ, hPprime, hQprime, hspan, hNP, -, -⟩ :=
    NumberField.primeDecomposition_split_of_kroneckerSym_discr hK hp hkron
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hNP
    exact hp.ne_zero hNP.symm
  have hndvd_p : ∀ k : ℕ, 0 < k → ¬ (Ideal.span {(p : integralClosure ℤ K)} ∣ P ^ k) := by
    intro k _ hdvd
    rw [hspan] at hdvd
    have hQdvd : Q ∣ P ^ k := (dvd_mul_left Q P).trans hdvd
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hspan
      have hp0 : (p : integralClosure ℤ K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact hp0 (Ideal.span_singleton_eq_bot.mp hspan)
    have hQP : Q ∣ P := (Ideal.prime_of_isPrime hQ0 hQprime).dvd_of_dvd_pow hQdvd
    have hPleQ : P ≤ Q := Ideal.dvd_iff_le.mp hQP
    have hPmax : P.IsMaximal := hPprime.isMaximal hP0
    exact hPQ (hPmax.eq_of_le hQprime.ne_top hPleQ)
  -- `p` does not divide `d` (otherwise `p ∣ discr K`, so `kroneckerSym (discr K) p = 0`).
  have hpndvd_d : ¬ ((p : ℤ) ∣ d) := by
    intro hpd
    have hdiscr := NumberField.discr_eq_of_sq_eq hK hs hsq (by omega)
    have hpdiscr : (p : ℤ) ∣ NumberField.discr K := by
      rw [hdiscr]
      split_ifs
      · exact hpd
      · exact dvd_mul_of_dvd_right hpd 4
    have hk0 : kroneckerSym (NumberField.discr K) p = 0 := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · rw [kroneckerSym_two]
        unfold kroneckerAtTwo
        have heven : NumberField.discr K % 2 = 0 := Int.emod_eq_zero_of_dvd hpdiscr
        simp [heven]
      · have hne2 : p ≠ 2 := by
          intro h2; subst h2; exact absurd hodd (by decide)
        have : Fact p.Prime := ⟨hp⟩
        rw [kroneckerSym_prime _ p hp]
        simp only [kroneckerAtPrime, hne2, ↓reduceIte, hp, ↓reduceDIte]
        rw [legendreSym.eq_zero_iff]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdiscr
    rw [hk0] at hkron
    norm_num at hkron
  -- Take `h = classNumber K > 0`, so `P^h = (α)`.
  let h := NumberField.classNumber K
  have hhpos : 0 < h := NumberField.classNumber_pos K
  let P' : Ideal (NumberField.RingOfIntegers K) := P
  have hP'0 : P' ≠ 0 := hP0
  let J : (Ideal (NumberField.RingOfIntegers K))⁰ := ⟨P', mem_nonZeroDivisors_of_ne_zero hP'0⟩
  have hprin : (P' ^ h).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J.2 h)).mp
    have hpow : ClassGroup.mk0 (J ^ h) = (ClassGroup.mk0 J) ^ h := map_pow _ J h
    rw [show ClassGroup.mk0 ⟨P' ^ h, pow_mem J.2 h⟩ = ClassGroup.mk0 (J ^ h) from rfl, hpow]
    exact pow_card_eq_one
  let := hprin
  obtain ⟨α, hα⟩ := Submodule.IsPrincipal.principal (P' ^ h)
  have hα' : P' ^ h = Ideal.span {α} := hα
  have hα_norm : |Algebra.norm ℚ (α : K)| = ((p : ℚ) ^ h) := by
    have habs : (Algebra.norm ℤ α).natAbs = p ^ h := by
      rw [← Ideal.absNorm_span_singleton, ← hα', map_pow]
      exact congrArg (· ^ h) hNP
    have hZ : |Algebra.norm ℤ α| = (p : ℤ) ^ h := by
      have := congrArg (fun m : ℕ => (m : ℤ)) habs
      simpa only [Int.natCast_natAbs, Nat.cast_pow] using this
    have hQ : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) :=
      Algebra.coe_norm_int α
    rw [← hQ]
    exact_mod_cast hZ
  have hα_ndvd : ∀ k : ℕ, 0 < k → ¬ ((p : NumberField.RingOfIntegers K) ∣ α ^ k) := by
    intro k hk hdvd
    apply hndvd_p (h * k) (Nat.mul_pos hhpos hk)
    change Ideal.span {(p : NumberField.RingOfIntegers K)} ∣ P' ^ (h * k)
    rw [pow_mul, hα', Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact hdvd
  -- Helper: given `β = x + y * s ∈ 𝓞 K` with `p ∤ β` and `|x^2 - d y^2| = p^L`, get `IsCoprime`.
  have hcop_of_ndvd : ∀ (k : ℕ) (x y : ℤ), 0 < k →
      ((α ^ k : NumberField.RingOfIntegers K) : K) = (x : K) + (y : K) * s →
      |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ (h * k) →
      IsCoprime x (d * y) := by
    intro k x y hk hxy hnorm
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hqx : (q : ℤ) ∣ x := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_left _ _)
    have hqdy : (q : ℤ) ∣ d * y := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_right _ _)
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
    have hqnorm : (q : ℤ) ∣ (p : ℤ) ^ (h * k) := by
      rw [← hnorm, dvd_abs]
      exact dvd_sub (dvd_pow hqx two_ne_zero) (by
        rw [show d * y ^ 2 = (d * y) * y by ring]
        exact dvd_mul_of_dvd_left hqdy y)
    have hqeq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hqp hp).mp
        (Int.natCast_dvd_natCast.mp (hqZ.dvd_of_dvd_pow hqnorm))
    subst q
    have hpy : (p : ℤ) ∣ y := (hqZ.dvd_or_dvd hqdy).resolve_left hpndvd_d
    obtain ⟨x', hx'⟩ := hqx
    obtain ⟨y', hy'⟩ := hpy
    have hmem : ((x' : K) + (y' : K) * s) ∈ integralClosure ℤ K := by
      have hsint : s ∈ integralClosure ℤ K := by
        rw [NumberField.mem_integralClosure_iff_of_sq_eq hK hs hsq (by omega)]
        split_ifs
        · exact ⟨-1, 2, by push_cast; ring⟩
        · exact ⟨0, 1, by push_cast; ring⟩
      have hx'int : (x' : K) ∈ integralClosure ℤ K := by simp
      have hy'int : (y' : K) ∈ integralClosure ℤ K := by simp
      exact add_mem hx'int (mul_mem hy'int hsint)
    apply hα_ndvd k hk
    refine ⟨⟨(x' : K) + (y' : K) * s, hmem⟩, ?_⟩
    apply Subtype.ext
    change ((α ^ k : NumberField.RingOfIntegers K) : K) = (p : K) * ((x' : K) + (y' : K) * s)
    rw [hxy, hx', hy']
    push_cast; ring
  -- Now extract `(x, y)` from `mem_integralClosure_iff_of_sq_eq`.
  obtain ⟨a, b, hab⟩ := (NumberField.mem_integralClosure_iff_of_sq_eq hK hs hsq (by omega)
    (α : K)).mp α.2
  split_ifs at hab with hd4
  · -- Case `d % 4 = 1`: `α = ((2*a + b) + b*s)/2`.
    let x₀ : ℤ := 2 * a + b
    let y₀ : ℤ := b
    have hα_eq : (α : K) = (((x₀ : ℚ) / 2 : ℚ) : K) + (((y₀ : ℚ) / 2 : ℚ) : K) * s := by
      rw [hab]; dsimp only [x₀, y₀]; push_cast; ring
    have hnorm4 : |x₀ ^ 2 - d * y₀ ^ 2| = 4 * (p : ℤ) ^ h := by
      have hN := norm_add_mul_sq_eq hd hsq hK hs ((x₀ : ℚ) / 2) ((y₀ : ℚ) / 2)
      rw [← hα_eq] at hN
      rw [hN] at hα_norm
      have hQ : |((x₀ ^ 2 - d * y₀ ^ 2 : ℤ) : ℚ)| = ((4 * (p : ℤ) ^ h : ℤ) : ℚ) := by
        have h1 : ((x₀ : ℚ) / 2) ^ 2 - (d : ℚ) * ((y₀ : ℚ) / 2) ^ 2 =
            ((x₀ ^ 2 - d * y₀ ^ 2 : ℤ) : ℚ) / 4 := by push_cast; ring
        rw [h1, abs_div, show |(4 : ℚ)| = 4 by norm_num, div_eq_iff (by norm_num : (4 : ℚ) ≠ 0)]
          at hα_norm
        rw [hα_norm]; push_cast; ring
      exact_mod_cast hQ
    rcases hp.eq_two_or_odd' with rfl | hodd
    · -- `p = 2`
      simp only [Nat.cast_ofNat] at hnorm4
      by_cases hx0even : Even x₀
      · have hy0even : Even y₀ := by
          obtain ⟨u, hu⟩ := hx0even
          refine ⟨u - a, ?_⟩
          dsimp only [x₀, y₀] at hu ⊢; omega
        obtain ⟨x, hx⟩ := hx0even
        obtain ⟨y, hy⟩ := hy0even
        have hxy : ((α ^ 1 : NumberField.RingOfIntegers K) : K) = (x : K) + (y : K) * s := by
          rw [pow_one, hα_eq, hx, hy]; push_cast; ring
        have hnorm1 : |x ^ 2 - d * y ^ 2| = (2 : ℤ) ^ (h * 1) := by
          rw [mul_one]
          have : x₀ ^ 2 - d * y₀ ^ 2 = 4 * (x ^ 2 - d * y ^ 2) := by rw [hx, hy]; ring
          rw [this, abs_mul, show |(4 : ℤ)| = 4 by norm_num] at hnorm4
          omega
        exact ⟨Nat.prime_two, h, hhpos, x, y, hcop_of_ndvd 1 x y Nat.one_pos hxy hnorm1,
          by simpa using hnorm1⟩
      · refine ⟨Nat.prime_two, h + 2, by omega, x₀, y₀, ?_, ?_⟩
        · rw [Int.isCoprime_iff_gcd_eq_one]
          by_contra hgcd
          obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd
          have hqx : (q : ℤ) ∣ x₀ := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_left _ _)
          have hqdy : (q : ℤ) ∣ d * y₀ := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_right _ _)
          have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
          have hqnorm : (q : ℤ) ∣ (2 : ℤ) ^ (h + 2) := by
            have hpow : 4 * (2 : ℤ) ^ h = (2 : ℤ) ^ (h + 2) := by ring
            rw [← hpow, ← hnorm4, dvd_abs]
            exact dvd_sub (dvd_pow hqx two_ne_zero) (by
              rw [show d * y₀ ^ 2 = (d * y₀) * y₀ by ring]
              exact dvd_mul_of_dvd_left hqdy y₀)
          have hq2 : q = 2 :=
            (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
              (Int.natCast_dvd_natCast.mp (hqZ.dvd_of_dvd_pow hqnorm))
          subst q
          exact hx0even (even_iff_two_dvd.mpr hqx)
        · rw [hnorm4]; ring
    · -- `p` odd, `d % 4 = 1`: split `d % 8 = 1` vs `d % 8 = 5`.
      have hd8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
      rcases hd8 with hd1 | hd5
      · -- `d % 8 = 1`: `4 * p ^ h % 8 = 4`, so `Even x₀ ∧ Even y₀`!
        have hp_odd : Odd (p : ℤ) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k, by omega⟩
        have hp_pow_odd : ((p : ℤ) ^ h) % 2 = 1 := Int.odd_iff.mp (hp_odd.pow)
        have hz4 : (4 * (p : ℤ) ^ h) % 8 = 4 := by omega
        obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ :=
          even_of_abs_sq_sub_mul_sq_four_mod_eight d _ hd1 hz4 x₀ y₀ hnorm4
        have hxy : ((α ^ 1 : NumberField.RingOfIntegers K) : K) = (x : K) + (y : K) * s := by
          rw [pow_one, hα_eq, hx, hy]; push_cast; ring
        have hnorm1 : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ (h * 1) := by
          rw [mul_one]
          have : x₀ ^ 2 - d * y₀ ^ 2 = 4 * (x ^ 2 - d * y ^ 2) := by rw [hx, hy]; ring
          rw [this, abs_mul, show |(4 : ℤ)| = 4 by norm_num] at hnorm4
          omega
        exact ⟨hp, h, hhpos, x, y, hcop_of_ndvd 1 x y Nat.one_pos hxy hnorm1,
          by simpa using hnorm1⟩
      · -- `d % 8 = 5`: `α ^ 3 ∈ ℤ[s]`!
        have hx0_mod : x₀ % 2 = y₀ % 2 := by dsimp only [x₀, y₀]; omega
        have hdiv : (8 : ℤ) ∣ x₀ ^ 3 + 3 * d * x₀ * y₀ ^ 2 ∧
            (8 : ℤ) ∣ 3 * x₀ ^ 2 * y₀ + d * y₀ ^ 3 := by
          by_cases he : x₀ % 2 = 0
          · obtain ⟨u, hu⟩ : ∃ u : ℤ, x₀ = 2 * u := ⟨x₀ / 2, by omega⟩
            obtain ⟨v, hv⟩ : ∃ v : ℤ, y₀ = 2 * v := ⟨y₀ / 2, by omega⟩
            rw [hu, hv]
            exact ⟨⟨u ^ 3 + 3 * d * u * v ^ 2, by ring⟩, ⟨3 * u ^ 2 * v + d * v ^ 3, by ring⟩⟩
          · obtain ⟨u, hu⟩ : ∃ u : ℤ, x₀ = 2 * u + 1 := ⟨(x₀ - 1) / 2, by omega⟩
            obtain ⟨v, hv⟩ : ∃ v : ℤ, y₀ = 2 * v + 1 := ⟨(y₀ - 1) / 2, by omega⟩
            obtain ⟨d', hd'⟩ : ∃ d' : ℤ, d = 8 * d' + 5 := ⟨(d - 5) / 8, by omega⟩
            obtain ⟨ku, hku⟩ : ∃ ku : ℤ, u * (u + 1) = 2 * ku := by
              rcases Int.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
              · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
              · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
            obtain ⟨kv, hkv⟩ : ∃ kv : ℤ, v * (v + 1) = 2 * kv := by
              rcases Int.even_or_odd v with ⟨t, ht⟩ | ⟨t, ht⟩
              · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
              · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
            have hx2 : x₀ ^ 2 = 8 * ku + 1 := by
              rw [hu]; linear_combination 4 * hku
            have hy2 : y₀ ^ 2 = 8 * kv + 1 := by
              rw [hv]; linear_combination 4 * hkv
            constructor
            · refine ⟨x₀ * (ku + 2 + 3 * d' * (8 * kv + 1) + 15 * kv), ?_⟩
              calc x₀ ^ 3 + 3 * d * x₀ * y₀ ^ 2
                  = x₀ * (x₀ ^ 2 + 3 * d * y₀ ^ 2) := by ring
                _ = x₀ * ((8 * ku + 1) + 3 * (8 * d' + 5) * (8 * kv + 1)) := by
                    rw [hx2, hy2, hd']
                _ = _ := by ring
            · refine ⟨y₀ * (3 * ku + 1 + d' * (8 * kv + 1) + 5 * kv), ?_⟩
              calc 3 * x₀ ^ 2 * y₀ + d * y₀ ^ 3
                  = y₀ * (3 * x₀ ^ 2 + d * y₀ ^ 2) := by ring
                _ = y₀ * (3 * (8 * ku + 1) + (8 * d' + 5) * (8 * kv + 1)) := by
                    rw [hx2, hy2, hd']
                _ = _ := by ring
        obtain ⟨x, hx⟩ := hdiv.1
        obtain ⟨y, hy⟩ := hdiv.2
        have hcoe3 : ((α ^ 3 : NumberField.RingOfIntegers K) : K) = (α : K) ^ 3 :=
          map_pow (algebraMap (NumberField.RingOfIntegers K) K) α 3
        have hxy : ((α ^ 3 : NumberField.RingOfIntegers K) : K) = (x : K) + (y : K) * s := by
          rw [hcoe3, hα_eq]
          have hs3 : s ^ 3 = (d : K) * s := by rw [pow_succ, hs]
          have hcalc : ((((x₀ : ℚ) / 2 : ℚ) : K) + (((y₀ : ℚ) / 2 : ℚ) : K) * s) ^ 3 =
              ((x₀ ^ 3 + 3 * d * x₀ * y₀ ^ 2 : ℤ) : K) / 8 +
                ((3 * x₀ ^ 2 * y₀ + d * y₀ ^ 3 : ℤ) : K) / 8 * s := by
            push_cast
            calc ((x₀ : K) / 2 + (y₀ : K) / 2 * s) ^ 3
                = ((x₀ : K) ^ 3 + 3 * (x₀ : K) * (y₀ : K) ^ 2 * s ^ 2) / 8 +
                    (3 * (x₀ : K) ^ 2 * (y₀ : K) * s + (y₀ : K) ^ 3 * s ^ 3) / 8 := by ring
              _ = _ := by rw [hs, hs3]; ring
          rw [hcalc, hx, hy]
          push_cast; ring
        have hnorm3 : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ (h * 3) := by
          have hN := norm_add_mul_sq_eq hd hsq hK hs (x : ℚ) (y : ℚ)
          have hN3 : Algebra.norm ℚ (((α ^ 3 : NumberField.RingOfIntegers K) : K)) =
              (Algebra.norm ℚ (α : K)) ^ 3 := by
            rw [hcoe3, map_pow]
          rw [show ((x : ℚ) : K) = (x : K) from by simp,
            show ((y : ℚ) : K) = (y : K) from by simp, ← hxy, hN3] at hN
          have hQ : |((x ^ 2 - d * y ^ 2 : ℤ) : ℚ)| = (((p : ℤ) ^ (h * 3) : ℤ) : ℚ) := by
            have h3 : |Algebra.norm ℚ (α : K) ^ 3| = ((p : ℚ) ^ h) ^ 3 := by
              rw [abs_pow, hα_norm]
            have hcast : ((x ^ 2 - d * y ^ 2 : ℤ) : ℚ) = (x : ℚ) ^ 2 - (d : ℚ) * (y : ℚ) ^ 2 := by
              push_cast; ring
            rw [hcast, ← hN, h3, ← pow_mul]
            push_cast; rfl
          exact_mod_cast hQ
        exact ⟨hp, h * 3, by omega, x, y, hcop_of_ndvd 3 x y (by decide) hxy hnorm3, hnorm3⟩
  · -- Case `d % 4 ≠ 1`: `α = a + b * s ∈ ℤ[s]`!
    have hxy : ((α ^ 1 : NumberField.RingOfIntegers K) : K) = (a : K) + (b : K) * s := by
      rw [pow_one, hab]
    have hnorm1 : |a ^ 2 - d * b ^ 2| = (p : ℤ) ^ (h * 1) := by
      have hN := norm_add_mul_sq_eq hd hsq hK hs (a : ℚ) (b : ℚ)
      rw [show ((a : ℚ) : K) = (a : K) from by simp,
        show ((b : ℚ) : K) = (b : K) from by simp, ← hab] at hN
      rw [hN] at hα_norm
      have hQ : |((a ^ 2 - d * b ^ 2 : ℤ) : ℚ)| = (((p : ℤ) ^ (h * 1) : ℤ) : ℚ) := by
        have hcast : ((a ^ 2 - d * b ^ 2 : ℤ) : ℚ) = (a : ℚ) ^ 2 - (d : ℚ) * (b : ℚ) ^ 2 := by
          push_cast; ring
        rw [hcast, hα_norm, mul_one]
        push_cast; rfl
      exact_mod_cast hQ
    exact ⟨hp, h, hhpos, a, b, hcop_of_ndvd 1 a b Nat.one_pos hxy hnorm1,
      by simpa using hnorm1⟩

/-- **Strictly primitive primes are the split primes.** Let $d > 1$ be a square-free integer, let
$K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$ with $s^2 = d$,
and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 1 \pmod 8$, or that
$d \equiv 5 \pmod 8$ and every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$, or that
$d \equiv 2 \pmod 4$. Then $S(d)$, the set of primes $p$ for which $|x^2 - d y^2| = p^l$ has an
integral solution with $x$ and $d y$ coprime for some integer $l > 0$, is the set of primes $p$
that split in $K$, that is, for which exactly two prime ideals of $\mathcal{O}_K$ lie over
$p\mathbb{Z}$.

Every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$ exactly when the fundamental unit $\eta$ of
$K$ does, since the units are $\pm \eta^n$. The source also lists $d \equiv 3 \pmod 4$, where the
statement fails: $2 \in S(3)$ because $|1^2 - 3 \cdot 1^2| = 2$, but $2$ ramifies in
$\mathbb{Q}(\sqrt{3})$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(a)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d)
    (hcase : d % 8 = 1 ∨ (d % 8 = 5 ∧ ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) ∨ d % 4 = 2) :
    strictPrimitivePrimes d =
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    by_cases h2 : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2
    · obtain ⟨l, hl, x, y, hcop, hnorm⟩ := hp.2
      have hdvd : (p : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
        rw [← dvd_abs, hnorm]
        exact dvd_pow_self _ (Nat.ne_of_gt hl)
      exact (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 h2).mp
        ⟨x, y, hcop, hdvd⟩
    · -- `p = 2` and `d % 8 = 5` and all units lie in `ℤ[s]`: contradiction!
      push Not at h2
      obtain ⟨rfl, hd1ne, hd2ne⟩ := h2
      have ⟨hd5, hunits⟩ : d % 8 = 5 ∧ ∀ u : (NumberField.RingOfIntegers K)ˣ,
          ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s} := by
        rcases hcase with h1 | h5 | h4
        · exact absurd h1 hd1ne
        · exact h5
        · exact absurd h4 hd2ne
      exfalso
      obtain ⟨l, hl, x, y, hcop, hnorm⟩ := hp.2
      by_cases hl1 : l = 1
      · rw [hl1, pow_one] at hnorm
        exact abs_sq_sub_mul_sq_ne_of_two_mod_four d 2 (by omega) (by norm_num) x y hnorm
      · by_cases hl3 : 3 ≤ l
        · have hz8 : ((2 : ℤ) ^ l) % 8 = 0 := by
            have : (8 : ℤ) ∣ (2 : ℤ) ^ l := by
              simpa using pow_dvd_pow (2 : ℤ) hl3
            exact Int.emod_eq_zero_of_dvd this
          obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ :=
            even_of_abs_sq_sub_mul_sq_zero_mod_eight d _ hd5 hz8 x y hnorm
          have h2x : (2 : ℤ) ∣ x := ⟨x', by omega⟩
          have h2y : (2 : ℤ) ∣ d * y := ⟨d * y', by rw [hy']; ring⟩
          have hu2 : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' h2x h2y
          rcases Int.isUnit_iff.mp hu2 with h | h <;> norm_num at h
        · have hl2 : l = 2 := by omega
          rw [hl2] at hnorm
          -- `|x^2 - d y^2| = 4` with `IsCoprime x (d * y)`, so `x` and `y` are both odd.
          have hxodd : x % 2 = 1 := by
            by_contra hxe
            have h2x : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero (by omega)
            have h2y : (2 : ℤ) ∣ y := by
              have h4 : (4 : ℤ) ∣ x ^ 2 - d * y ^ 2 := by rw [← dvd_abs, hnorm]; norm_num
              have h2dy : (2 : ℤ) ∣ d * y ^ 2 := by
                have := dvd_sub (dvd_pow h2x two_ne_zero) ((show (2 : ℤ) ∣ 4 by decide).trans h4)
                simpa [sub_sub_cancel] using this
              have h2d : ¬((2 : ℤ) ∣ d) := fun h => by omega
              have h2p : Prime (2 : ℤ) := Int.prime_two
              exact h2p.dvd_of_dvd_pow ((h2p.dvd_or_dvd h2dy).resolve_left h2d)
            have hu2 : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' h2x (dvd_mul_of_dvd_right h2y d)
            rcases Int.isUnit_iff.mp hu2 with h | h <;> norm_num at h
          have hyodd : y % 2 = 1 := by
            have h2 : (2 : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
              rw [← dvd_abs, hnorm]; norm_num
            have hmod := Int.emod_eq_zero_of_dvd h2
            rw [Int.sub_emod, Int.mul_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y,
              hxodd, show d % 2 = 1 by omega] at hmod
            rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy
            · simp [hy] at hmod
            · exact hy
          -- Construct the unit `u = (x + y * s) / 2 ∈ (𝓞 K)ˣ`.
          have hmem_u : (((x : K) + (y : K) * s) / 2) ∈ integralClosure ℤ K := by
            rw [NumberField.mem_integralClosure_iff_of_sq_eq hK hs hsq (by omega)]
            simp only [show d % 4 = 1 by omega, ↓reduceIte]
            refine ⟨(x - y) / 2, y, ?_⟩
            have h2xy : (2 : ℤ) * ((x - y) / 2) = x - y := by omega
            have h2xyK : (2 : K) * (((x - y) / 2 : ℤ) : K) = (x : K) - (y : K) := by
              exact_mod_cast h2xy
            linear_combination -h2xyK / 2
          have hmem_v : (((x : K) - (y : K) * s) / 2) ∈ integralClosure ℤ K := by
            rw [NumberField.mem_integralClosure_iff_of_sq_eq hK hs hsq (by omega)]
            simp only [show d % 4 = 1 by omega, ↓reduceIte]
            refine ⟨(x + y) / 2, -y, ?_⟩
            have h2xy : (2 : ℤ) * ((x + y) / 2) = x + y := by omega
            have h2xyK : (2 : K) * (((x + y) / 2 : ℤ) : K) = (x : K) + (y : K) := by
              exact_mod_cast h2xy
            push_cast
            linear_combination -h2xyK / 2
          let α : NumberField.RingOfIntegers K := ⟨((x : K) + (y : K) * s) / 2, hmem_u⟩
          let β : NumberField.RingOfIntegers K := ⟨((x : K) - (y : K) * s) / 2, hmem_v⟩
          have hαβ : α * β = 1 ∨ α * β = -1 := by
            have hprod : ((α * β : NumberField.RingOfIntegers K) : K) =
                ((x ^ 2 - d * y ^ 2 : ℤ) : K) / 4 := by
              change (((x : K) + (y : K) * s) / 2) * (((x : K) - (y : K) * s) / 2) = _
              push_cast
              calc (((x : K) + (y : K) * s) / 2) * (((x : K) - (y : K) * s) / 2)
                  = ((x : K) ^ 2 - (y : K) ^ 2 * s ^ 2) / 4 := by ring
                _ = _ := by rw [hs]; ring
            rcases eq_or_eq_neg_of_abs_eq hnorm with h4 | h4
            · left; apply Subtype.ext
              change ((α * β : NumberField.RingOfIntegers K) : K) = 1
              rw [hprod, h4]; push_cast; norm_num
            · right; apply Subtype.ext
              change ((α * β : NumberField.RingOfIntegers K) : K) = -1
              rw [hprod, h4]; push_cast; norm_num
          classical
          let u : (NumberField.RingOfIntegers K)ˣ :=
            if h1 : α * β = 1 then ⟨α, β, h1, by rw [mul_comm, h1]⟩
            else ⟨α, -β, by
              have hm1 := hαβ.resolve_left h1
              rw [mul_neg, hm1, neg_neg], by
              have hm1 := hαβ.resolve_left h1
              rw [neg_mul, mul_comm, hm1, neg_neg]⟩
          have hu_val : ((u : NumberField.RingOfIntegers K) : K) = ((x : K) + (y : K) * s) / 2 := by
            dsimp only [u]; split_ifs <;> rfl
          have hu_adj := hunits u
          rw [hu_val, adjoin_sq_iff hs] at hu_adj
          obtain ⟨a, b, hab⟩ := hu_adj
          have hy2b : y = 2 * b := by
            by_contra hne
            have hneK : ((y : K) - 2 * (b : K)) ≠ 0 := by
              have : ((y - 2 * b : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
              simpa using this
            have hseq : ((((2 * a - x : ℤ) : ℚ) / ((y - 2 * b : ℤ) : ℚ) : ℚ) : K) = s := by
              push_cast
              rw [div_eq_iff hneK]
              linear_combination -2 * hab
            exact not_mem_range_rat_of_sq_eq hd hsq hs _ hseq
          omega
  · rintro ⟨hp, hsplit⟩
    exact mem_strictPrimitivePrimes_of_split hd hsq K hK s hs hp hsplit

/-- **Strictly primitive primes are 2 and the split primes.** Let $d > 1$ be a square-free
integer, let $K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$
with $s^2 = d$, and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 5 \pmod 8$
and that some unit of $\mathcal{O}_K$ does not lie in $\mathbb{Z}[s]$ (equivalently, the
fundamental unit of $K$ does not lie in $\mathbb{Z}[s]$). Then $S(d)$, the set of primes $p$ for
which $|x^2 - d y^2| = p^l$ has an integral solution with $x$ and $d y$ coprime for some integer
$l > 0$, consists of $2$ together with the primes $p$ that split in $K$, that is, for which
exactly two prime ideals of $\mathcal{O}_K$ lie over $p\mathbb{Z}$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(b)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split_insert_two (d : ℤ) (hd : 1 < d)
    (hsq : Squarefree d) (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    strictPrimitivePrimes d = insert 2
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · intro hp
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      refine ⟨hp.1, ?_⟩
      obtain ⟨l, hl, x, y, hcop, hnorm⟩ := hp.2
      have hdvd : (p : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
        rw [← dvd_abs, hnorm]
        exact dvd_pow_self _ (Nat.ne_of_gt hl)
      exact (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 (Or.inl hp2)).mp
        ⟨x, y, hcop, hdvd⟩
  · rintro (rfl | ⟨hp, hsplit⟩)
    · -- Show `2 ∈ strictPrimitivePrimes d` from `u ∈ (𝓞 K)ˣ \ ℤ[s]`.
      obtain ⟨u, hu⟩ := hη
      obtain ⟨a, b, hab⟩ := (NumberField.mem_integralClosure_iff_of_sq_eq hK hs hsq (by omega)
        ((u : NumberField.RingOfIntegers K) : K)).mp (u : NumberField.RingOfIntegers K).2
      simp only [show d % 4 = 1 by omega, ↓reduceIte] at hab
      let x : ℤ := 2 * a + b
      let y : ℤ := b
      have hb_odd : b % 2 = 1 := by
        by_contra hbe
        apply hu
        rw [adjoin_sq_iff hs]
        refine ⟨a + b / 2, b / 2, ?_⟩
        have hb2 : 2 * (b / 2) = b := by omega
        have hb2K : (2 : K) * ((b / 2 : ℤ) : K) = (b : K) := by exact_mod_cast hb2
        rw [hab]; push_cast; linear_combination -hb2K / 2 - hb2K * s / 2
      have hx_odd : x % 2 = 1 := by dsimp only [x]; omega
      have hu_eq : ((u : NumberField.RingOfIntegers K) : K) =
          (((x : ℚ) / 2 : ℚ) : K) + (((y : ℚ) / 2 : ℚ) : K) * s := by
        rw [hab]; dsimp only [x, y]; push_cast; ring
      have hnorm_u : |Algebra.norm ℚ ((u : NumberField.RingOfIntegers K) : K)| = 1 := by
        have hunit : IsUnit (Algebra.norm ℤ (u : NumberField.RingOfIntegers K)) :=
          Units.isUnit (Units.map (Algebra.norm ℤ) u)
        have hZ : |Algebra.norm ℤ (u : NumberField.RingOfIntegers K)| = 1 := by
          rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
        rw [← Algebra.coe_norm_int]
        exact_mod_cast hZ
      have hnorm4 : |x ^ 2 - d * y ^ 2| = (2 : ℤ) ^ 2 := by
        have hN := norm_add_mul_sq_eq hd hsq hK hs ((x : ℚ) / 2) ((y : ℚ) / 2)
        rw [← hu_eq] at hN
        rw [hN] at hnorm_u
        have hQ : |((x ^ 2 - d * y ^ 2 : ℤ) : ℚ)| = (((2 : ℤ) ^ 2 : ℤ) : ℚ) := by
          have h1 : ((x : ℚ) / 2) ^ 2 - (d : ℚ) * ((y : ℚ) / 2) ^ 2 =
              ((x ^ 2 - d * y ^ 2 : ℤ) : ℚ) / 4 := by push_cast; ring
          rw [h1, abs_div, show |(4 : ℚ)| = 4 by norm_num, div_eq_iff (by norm_num : (4 : ℚ) ≠ 0)]
            at hnorm_u
          rw [hnorm_u]; norm_num
        exact_mod_cast hQ
      refine ⟨Nat.prime_two, 2, by decide, x, y, ?_, hnorm4⟩
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hgcd
      obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd
      have hqx : (q : ℤ) ∣ x := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_left _ _)
      have hqdy : (q : ℤ) ∣ d * y := (Int.natCast_dvd.mpr hqdvd).trans (Int.gcd_dvd_right _ _)
      have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
      have hqnorm : (q : ℤ) ∣ (2 : ℤ) ^ 2 := by
        rw [← hnorm4, dvd_abs]
        exact dvd_sub (dvd_pow hqx two_ne_zero) (by
          rw [show d * y ^ 2 = (d * y) * y by ring]
          exact dvd_mul_of_dvd_left hqdy y)
      have hq2 : q = 2 :=
        (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
          (Int.natCast_dvd_natCast.mp (hqZ.dvd_of_dvd_pow hqnorm))
      subst hq2
      have := Int.emod_eq_zero_of_dvd hqx
      omega
    · exact mem_strictPrimitivePrimes_of_split hd hsq K hK s hs hp hsplit

end

end MetaMathlibExt
