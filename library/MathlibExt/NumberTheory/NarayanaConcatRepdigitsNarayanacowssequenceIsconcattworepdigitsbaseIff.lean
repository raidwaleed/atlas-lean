/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert
public import MathlibExt.NumberTheory.NarayanaConcatRepdigits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Height.NumberField
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Certificate
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex

/-!
# Two blocks of repeated digits in Narayana numbers

The dominant root of the recurrence gives two approximations by products of powers.
Dirichlet approximation groups the factors so that a two-logarithm estimate bounds the
index by `2 ^ 900`. Rational interval arithmetic then bounds the length of the leading
block. A long trailing block forces a congruence at a prime dividing the base, which
we check by lifting residue classes of the index.

For indices through 10000 the search carries three consecutive recurrence values. It reads
digits from the right and stops as soon as it encounters a second change of digit.
-/


namespace MetaMathlibExt

private lemma root_exists :
    ∃ x : ℝ, x ∈ Set.Icc (146 / 100) (147 / 100) ∧ x ^ 3 = x ^ 2 + 1 := by
  let f (x : ℝ) := x ^ 3 - x ^ 2 - 1
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (a := (146 / 100 : ℝ)) (b := 147 / 100)
    (by norm_num) (f := f) (by fun_prop) (show 0 ∈ Set.Icc _ _ by norm_num [f])
  exact ⟨x, hx, by dsimp [f] at h; linarith⟩

private noncomputable def root := Classical.choose root_exists

private lemma root_mem : root ∈ Set.Icc (146 / 100 : ℝ) (147 / 100) :=
  (Classical.choose_spec root_exists).1

private lemma root_cube : root ^ 3 = root ^ 2 + 1 := (Classical.choose_spec root_exists).2

private noncomputable def coefficient : ℝ := 1 / (3 * root - 2)

private lemma coefficient_identity : coefficient * (3 * root - 2) = 1 := by
  rw [coefficient, one_div, inv_mul_cancel₀]
  linarith [root_mem.1]

private lemma coefficient_mem : coefficient ∈ Set.Icc (2 / 5 : ℝ) (1 / 2) := by
  have hp : 0 < 3 * root - 2 := by linarith [root_mem.1]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [root_mem.2]
  · apply (div_le_iff₀ hp).mpr
    linarith [root_mem.1]

private noncomputable def remainder (n : ℕ) : ℝ :=
  narayanaCowsSequence n - coefficient * root ^ n

private lemma remainder_step (n : ℕ) :
    remainder (n + 2) + (root - 1) * remainder (n + 1) +
      (root ^ 2 - root) * remainder n = 0 := by
  have hc := root_cube
  have recN (k : ℕ) : (narayanaCowsSequence (k + 3) : ℝ) =
      narayanaCowsSequence (k + 2) + (narayanaCowsSequence k : ℝ) := Nat.cast_add ..
  have hpow (k : ℕ) : root ^ (k + 3) = root ^ (k + 2) + root ^ k := by
    rw [pow_add, hc, mul_add, mul_one, pow_add]
  have hrec (k : ℕ) : remainder (k + 3) = remainder (k + 2) + remainder k := by
    simp only [remainder, recN, hpow]
    ring
  induction n with
  | zero =>
    norm_num [remainder, narayanaCowsSequence]
    linear_combination -root * coefficient_identity
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by omega, hrec]
    linear_combination root * ih - remainder k * hc

private lemma remainder_abs (n : ℕ) : |remainder n| ≤ 2 := by
  let s := root ^ 2 - root
  let r := root - 1
  let q (x y : ℝ) := s * x ^ 2 + r * x * y + y ^ 2
  have hr : 0 ≤ r ∧ r ≤ 1 / 2 := by dsimp [r]; constructor <;> linarith [root_mem.1, root_mem.2]
  have hs : 1 / 2 ≤ s ∧ s ≤ 1 := by
    have hi := root_mem.2
    have lo := root_mem.1
    dsimp [s]
    constructor
    · nlinarith [sq_nonneg (root - 146 / 100)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ root + 147 / 100 by linarith)]
  have hl (x y : ℝ) : x ^ 2 ≤ 4 * q x y := by
    dsimp [q]
    nlinarith [mul_nonneg hr.1 (sq_nonneg (x + y)),
      mul_nonneg (sub_nonneg.mpr hr.2) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      mul_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg x), sq_nonneg y]
  have hq (k : ℕ) : q (remainder k) (remainder (k + 1)) ≤ 1 := by
    induction k with
    | zero =>
      have ha := coefficient_mem
      have hcr : 0 ≤ coefficient * root ∧ coefficient * root ≤ 1 := by
        constructor
        · exact mul_nonneg (by linarith [ha.1]) (by linarith [root_mem.1])
        · exact (mul_le_mul ha.2 root_mem.2 (by linarith [root_mem.1]) (by norm_num)).trans
            (by norm_num)
      norm_num [q, remainder, narayanaCowsSequence]
      have hcross := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hr.1 (show -coefficient ≤ 0 by linarith [ha.1]))
        (sub_nonneg.mpr hcr.2)
      have hsmall : 1 / 2 ≤ coefficient * root :=
        (by norm_num : (1 / 2 : ℝ) ≤ 2 / 5 * (146 / 100)).trans
          (mul_le_mul ha.1 root_mem.1 (by norm_num) (by linarith [ha.1]))
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg coefficient),
        mul_self_le_mul_self (by linarith [ha.1]) ha.2,
        mul_nonneg (sub_nonneg.mpr hcr.2) (sub_nonneg.mpr hsmall)]
    | succ k ih =>
      have h := remainder_step k
      change remainder (k + 2) + r * remainder (k + 1) + s * remainder k = 0 at h
      rw [show remainder (k + 1 + 1) = -(r * remainder (k + 1) + s * remainder k) by linarith]
      have he (x y : ℝ) : q y (-(r * y + s * x)) = s * q x y := by dsimp [q]; ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (by linarith [hs.2])
  have hsq := hl (remainder n) (remainder (n + 1))
  rw [abs_le]
  constructor <;> nlinarith [hq n, sq_nonneg (remainder n + 2), sq_nonneg (remainder n - 2)]

-- Subtract a multiple of a short integer vector approximating the slope L/n.
private lemma split_exponents {n L Q : ℕ} (hn : 0 < n) (hL : L ≤ 2 * n) (hQ : 0 < Q) :
    ∃ q p h r s : ℤ, (n : ℤ) = q * h + r ∧ (L : ℤ) = p * h + s ∧
      0 < q ∧ q ≤ Q ∧ |(p : ℝ)| ≤ 3 * q ∧ |(h : ℝ)| ≤ n ∧ |(r : ℝ)| ≤ q ∧
      (q : ℝ) * |(s : ℝ)| ≤ (n : ℝ) / Q + 3 * Q ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL' : (L : ℝ) ≤ 2 * n := by exact_mod_cast hL
  obtain ⟨p, q, hq, hqQ, hδ⟩ := Real.exists_int_int_abs_mul_sub_le ((L : ℝ) / n) hQ
  let h : ℤ := n / q
  let r : ℤ := n % q
  let s : ℤ := L - p * h
  have hnq : (n : ℤ) = q * h + r := (Int.mul_ediv_add_emod ..).symm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hq.ne'
  have hrq : r < q := Int.emod_lt_of_pos _ hq
  have hr' : |(r : ℝ)| ≤ q := by rw [abs_of_nonneg (by exact_mod_cast hr0)]; exact_mod_cast hrq.le
  have ht : 1 / ((Q : ℝ) + 1) ≤ 1 / Q :=
    one_div_le_one_div_of_le hQ' (by linarith)
  have h₁ : 1 / (Q : ℝ) ≤ 1 :=
    (div_le_iff₀ hQ').mpr (by simpa using (show (1 : ℝ) ≤ Q by exact_mod_cast hQ))
  have hp' : |(p : ℝ)| ≤ 3 * q := by
    have h := abs_le.mp (hδ.trans (ht.trans h₁))
    have h0 : 0 ≤ (q : ℝ) * (L / (n : ℝ)) := by positivity
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn').mpr hL') (by linarith : (0 : ℝ) ≤ q)
    rw [abs_le]
    constructor <;> linarith
  have hdist : |(q : ℝ) * L - p * n| ≤ (n : ℝ) / Q := by
    calc
      _ = |((q : ℝ) * (L / (n : ℝ)) - p) * n| := by field_simp
      _ = |(q : ℝ) * (L / (n : ℝ)) - p| * n := by rw [abs_mul, abs_of_pos hn']
      _ ≤ 1 / (Q : ℝ) * n := mul_le_mul_of_nonneg_right (hδ.trans ht) hn'.le
      _ = _ := by ring
  have hdet : q * s = (q * L - p * n) + p * r := by dsimp [s]; linear_combination p * hnq
  refine ⟨q, p, h, r, s, hnq, by dsimp [s]; ring, hq, hqQ, hp', ?_, hr', ?_⟩
  · have h0 : 0 ≤ h := Int.ediv_nonneg (by positivity) hq.le
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    have hh : h ≤ (n : ℤ) := by nlinarith [mul_nonneg (show 0 ≤ q - 1 by omega) h0]
    exact_mod_cast hh
  · have hrQ := hr'.trans hqQ'
    have hpQ := hp'.trans (mul_le_mul_of_nonneg_left hqQ' (by norm_num))
    have he : (q : ℝ) * s = ((q : ℝ) * L - p * n) + p * r := by exact_mod_cast hdet
    calc
      _ = |(q : ℝ) * s| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (q : ℝ))]
      _ ≤ |(q : ℝ) * L - p * n| + |(p : ℝ) * r| := he ▸ abs_add_le ..
      _ ≤ (n : ℝ) / Q + 3 * Q ^ 2 := by
        rw [abs_mul]
        nlinarith [mul_le_mul hpQ hrQ (abs_nonneg _) (by positivity)]

section Separation

open Height
variable {K : Type*} [Field K] [NumberField K] {f : K →+* ℝ}

private structure LogBound (f : K →+* ℝ) (x : K) (A : ℝ) : Prop where
  pos : 0 < f x
  height : logHeight₁ x ≤ A
  log : |Real.log (f x)| ≤ A

private lemma LogBound.mul {x y : K} {A B : ℝ} (ha : LogBound f x A) (hb : LogBound f y B) :
    LogBound f (x * y) (A + B) := by
  refine ⟨by rw [map_mul]; exact mul_pos ha.pos hb.pos,
    (logHeight₁_mul_le ..).trans (add_le_add ha.height hb.height), ?_⟩
  rw [map_mul, Real.log_mul ha.pos.ne' hb.pos.ne']
  exact (abs_add_le ..).trans (add_le_add ha.log hb.log)

private lemma LogBound.zpow {x : K} {A : ℝ} (ha : LogBound f x A) (k : ℤ) :
    LogBound f (x ^ k) (|(k : ℝ)| * A) := by
  have hk : (k.natAbs : ℝ) = |(k : ℝ)| := by
    cases k with
    | ofNat m => simp
    | negSucc m => simp [abs_of_nonpos (show -1 + -(m : ℝ) ≤ 0 by linarith)]
  refine ⟨by rw [map_zpow₀]; exact zpow_pos ha.pos _, ?_, ?_⟩
  · rw [logHeight₁_zpow, hk]
    exact mul_le_mul_of_nonneg_left ha.height (abs_nonneg _)
  · rw [map_zpow₀, Real.log_zpow, abs_mul]
    exact mul_le_mul_of_nonneg_left ha.log (abs_nonneg _)

private lemma LogBound.matveev {x y : K} {A B : ℝ} (hx : LogBound f x A) (hy : LogBound f y B)
    (ha : 0.16 ≤ A) (hb : 0.16 ≤ B) (hd : Module.finrank ℚ K ≤ 3) (h : ℤ)
    {n : ℕ} (hn : 1 ≤ n) (hh : |(h : ℝ)| ≤ n) (hne : f x ^ h * f y ≠ 1) :
    Real.exp (-(10 ^ 14 * A * B * (1 + Real.log (2 * (n : ℝ))))) < |f x ^ h * f y - 1| := by
  let g := Complex.ofRealHom.comp f
  have hs (z : K) (C : ℝ) (hz : LogBound f z C) (hc : 0.16 ≤ C) :
      max (max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ z) ‖Complex.log (g z)‖)
        0.16 ≤ C := by
    rw [MatveevTwoLogsComplex.Internal.normalized]
    change max (max _ ‖Complex.log (f z : ℂ)‖) _ ≤ _
    rw [← Complex.ofReal_log hz.pos.le, Complex.norm_real, Real.norm_eq_abs]
    exact max_le (max_le hz.height hz.log) hc
  have h' : (g x ^ h * g y ^ (1 : ℤ) - 1) ≠ 0 := by
    change ((f x : ℂ) ^ h * (f y : ℂ) ^ (1 : ℤ) - 1) ≠ 0
    rw [zpow_one]
    exact_mod_cast sub_ne_zero.mpr hne
  have hr := matveev_two_logs_complex_lower_bound g
    (show x ≠ 0 from fun e => by simpa [e] using hx.pos)
    (show y ≠ 0 from fun e => by simpa [e] using hy.pos)
    h 1 hh (by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn)) (hs x A hx ha)
    (hs y B hy hb) h'
  change _ < ‖(f x : ℂ) ^ h * (f y : ℂ) ^ (1 : ℤ) - 1‖ at hr
  rw [zpow_one, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hr
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg ?_)) hr
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd3 : (Module.finrank ℚ K : ℝ) ≤ 3 := by exact_mod_cast hd
  have hlog : Real.log (Module.finrank ℚ K : ℝ) ≤ 2 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hn' : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  calc
    _ ≤ 9.20483 * 10 ^ 11 * (3 : ℝ) ^ 2 * A * B * (1 + 2) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ B)]

-- Write the power product as u^h * v. Only the height of v involves the coefficient z.
private lemma separation {α b z : K} {A W : ℝ} (hα : LogBound f α 16)
    (hb : LogBound f b 16) (hz : LogBound f z A) (hd : Module.finrank ℚ K ≤ 3)
    {n L Q : ℕ} (hn : 0 < n) (hL : L ≤ 2 * n) (hQ : 0 < Q)
    (hne : f z * f α ^ n / f b ^ L ≠ 1)
    (hsmall : |f z * f α ^ n / f b ^ L - 1| ≤ Real.exp (-W)) :
    W ≤ 10 ^ 19 * (1 + Real.log (2 * (n : ℝ))) *
      (Q * (A + 1) + (Q : ℝ) ^ 2 + n / (Q : ℝ)) := by
  obtain ⟨q, p, h, r, s, hN, hE, hq, hqQ, hp, hh, hr, hs⟩ := split_exponents hn hL hQ
  let u := α ^ q * b ^ (-p)
  let v := z * (α ^ r * b ^ (-s))
  have hA : 0 ≤ A := (abs_nonneg _).trans hz.log
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hu₀ := (hα.zpow q).mul (hb.zpow (-p))
  have hv₀ := hz.mul ((hα.zpow r).mul (hb.zpow (-s)))
  simp only [Int.cast_neg, abs_neg, abs_of_pos (show 0 < (q : ℝ) by linarith)] at hu₀
  simp only [Int.cast_neg, abs_neg] at hv₀
  have hu : LogBound f u (64 * q) :=
    ⟨hu₀.pos, by linarith [hu₀.height], by linarith [hu₀.log]⟩
  let V := A + 1 + 16 * (q + |(s : ℝ)|)
  have hv : LogBound f v V :=
    ⟨hv₀.pos, by dsimp [V]; linarith [hv₀.height], by dsimp [V]; linarith [hv₀.log]⟩
  have α₀ : f α ≠ 0 := hα.pos.ne'
  have b₀ : f b ≠ 0 := hb.pos.ne'
  have he : f u ^ h * f v = f z * f α ^ n / f b ^ L := by
    simp only [u, v, map_mul, map_zpow₀, mul_zpow, ← zpow_mul]
    rw [← zpow_natCast, hN, zpow_add₀ α₀, ← zpow_natCast (f b), hE, div_eq_mul_inv,
      ← zpow_neg, neg_add, zpow_add₀ b₀, neg_mul]
    ring
  have hV : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg (s : ℝ)]
  have hl := hu.matveev hv (by linarith) (by linarith) hd h hn hh (he ▸ hne)
  rw [he] at hl
  have hW := Real.exp_lt_exp.mp (hl.trans_le hsmall)
  have hln : 0 ≤ 1 + Real.log (2 * (n : ℝ)) := by
    have : 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
    linarith [Real.log_nonneg this]
  refine (le_of_lt (neg_lt_neg_iff.mp hW)).trans ?_
  rw [mul_comm (10 ^ 19 * _) _]
  have hqA := mul_le_mul_of_nonneg_right hqQ' (show 0 ≤ A + 1 by linarith)
  have hq₂ := pow_le_pow_left₀ (show (0 : ℝ) ≤ q by linarith) hqQ' 2
  have hprod : 10 ^ 14 * (64 * (q : ℝ)) * V ≤
      ((Q : ℝ) * (A + 1) + Q ^ 2 + n / Q) * 10 ^ 19 := by
    dsimp [V]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Q by positivity) (show 0 ≤ A + 1 by linarith),
      div_nonneg (show (0 : ℝ) ≤ n by positivity) (show (0 : ℝ) ≤ Q by positivity),
      sq_nonneg (Q : ℝ)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hprod hln

end Separation

noncomputable section Cubic

open Polynomial

private def characteristic (R : Type*) [Ring R] : R[X] := X ^ 3 - (X ^ 2 + 1)

private lemma characteristic_monic (R : Type*) [Ring R] [Nontrivial R] :
    (characteristic R).Monic := by
  apply monic_X_pow_sub
  compute_degree!

private lemma root_minpoly : minpoly ℚ root = characteristic ℚ := by
  have degree : (characteristic ℚ).natDegree = 3 := by unfold characteristic; compute_degree!
  have ir : Irreducible (characteristic ℚ) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [degree])
    intro x hx
    have hx' : x ^ 3 - (x ^ 2 + 1) = 0 := by simpa [IsRoot, characteristic] using hx
    have hz : aeval x (characteristic ℤ) = 0 := by simpa [characteristic] using hx'
    obtain ⟨j, hj⟩ := isInteger_of_is_root_of_monic (characteristic_monic ℤ) hz
    have hc : j ^ 3 - (j ^ 2 + 1) = 0 := by
      rw [← hj] at hx'
      change (j : ℚ) ^ 3 - ((j : ℚ) ^ 2 + 1) = 0 at hx'
      exact_mod_cast hx'
    have hu : j * (j ^ 2 - j) = 1 := by linarith only [hc]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> simp [h] at hc
  exact (minpoly.eq_of_irreducible_of_monic ir (by simp [characteristic, root_cube])
    (characteristic_monic ℚ)).symm

private lemma dominant_irrational {n : ℕ} (hn : 2 ≤ n) (u : ℚ) :
    coefficient * root ^ n ≠ u := by
  have expand (k : ℕ) : ∃ a b c : ℕ, 0 < c ∧
      root ^ (k + 2) = a + b * root + c * root ^ 2 := by
    induction k with
    | zero => exact ⟨0, 0, 1, by decide, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, c, hc, he⟩ := ih
      refine ⟨c, a, b + c, by omega, ?_⟩
      rw [pow_succ, he, Nat.cast_add]
      linear_combination (c : ℝ) * root_cube
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a, b, c, hc, he⟩ := expand k
  intro h
  have h' : root ^ (k + 2) = (u : ℝ) * (3 * root - 2) := by
    rw [← h]
    linear_combination -(root ^ (k + 2)) * coefficient_identity
  let P : ℚ[X] := C (c : ℚ) * X ^ 2 + C ((b : ℚ) - 3 * u) * X + C ((a : ℚ) + 2 * u)
  have ev : aeval root P = 0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_natCast,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    linarith
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
    positivity
  have hP : P ≠ 0 := by intro h; simp [h] at hdeg
  have := natDegree_le_of_dvd (minpoly.dvd ℚ root ev) hP
  rw [root_minpoly, hdeg] at this
  have h₃ : (characteristic ℚ).natDegree = 3 := by unfold characteristic; compute_degree!
  omega

private abbrev Cubic := IntermediateField.adjoin ℚ ({root} : Set ℝ)

private lemma root_integral : IsIntegral ℚ root :=
  ⟨characteristic ℚ, characteristic_monic ℚ, by simp [characteristic, root_cube]⟩

private noncomputable instance : FiniteDimensional ℚ Cubic :=
  IntermediateField.adjoin.finiteDimensional root_integral

private noncomputable instance : NumberField Cubic := {}

private lemma cubic_degree : Module.finrank ℚ Cubic = 3 := by
  rw [IntermediateField.adjoin.finrank root_integral, root_minpoly]
  unfold characteristic
  compute_degree!

private noncomputable def algebraicRoot : Cubic :=
  ⟨root, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

private abbrev embed : Cubic →+* ℝ := Cubic.toSubfield.subtype

private lemma height_nat (m : ℕ) : Height.logHeight₁ (m : Cubic) ≤ 3 * Real.log m := by
  have h := Height.logHeight₁_sum_le (Finset.range m) (fun _ => (1 : Cubic))
  simpa [NumberField.totalWeight_eq_finrank, cubic_degree] using h

private lemma root_log_bound : LogBound embed algebraicRoot 16 := by
  have hId : algebraicRoot ^ 3 = algebraicRoot ^ 2 + 1 := Subtype.ext root_cube
  have h := Height.logHeight₁_add_le (algebraicRoot ^ 2) 1
  rw [← hId, Height.logHeight₁_pow, Height.logHeight₁_pow, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, cubic_degree] at h
  norm_num at h
  have hp : 1 < root := by linarith [root_mem.1]
  refine ⟨zero_lt_one.trans hp, by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))],
    ?_⟩
  change |Real.log root| ≤ 16
  rw [abs_of_nonneg (Real.log_nonneg hp.le)]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hp), root_mem.2]

end Cubic

private lemma LogBound.mono {K : Type*} [Field K] [NumberField K] {f : K →+* ℝ}
    {x : K} {A B : ℝ} (hx : LogBound f x A) (h : A ≤ B) : LogBound f x B :=
  ⟨hx.pos, hx.height.trans h, hx.log.trans h⟩

private lemma LogBound.inv {K : Type*} [Field K] [NumberField K] {f : K →+* ℝ}
    {x : K} {A : ℝ} (hx : LogBound f x A) : LogBound f x⁻¹ A := by
  simpa using hx.zpow (-1)

private lemma nat_log_bound {m : ℕ} (hm : 1 ≤ m) : LogBound embed (m : Cubic) (3 * Real.log m) := by
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨by simpa using (show (0 : ℝ) < m by linarith), height_nat m, ?_⟩
  rw [map_natCast, abs_of_nonneg (Real.log_nonneg h1)]
  linarith [Real.log_nonneg h1]

private lemma small_nat_log_bound {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ 9) :
    LogBound embed (m : Cubic) 16 := by
  apply (nat_log_bound hm).mono
  have h := Real.log_le_log (show 0 < (m : ℝ) by positivity)
    (show (m : ℝ) ≤ (3 : ℝ) ^ 2 by norm_num; exact_mod_cast hle)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma denominator_log_bound : LogBound embed (3 * algebraicRoot - 2) 60 := by
  have h3 := (small_nat_log_bound (m := 3) (by decide) (by decide)).height
  have h2 := (small_nat_log_bound (m := 2) (by decide) (by decide)).height
  norm_num at h2 h3
  have h := Height.logHeight₁_sub_le (3 * algebraicRoot) 2
  rw [NumberField.totalWeight_eq_finrank, cubic_degree] at h
  norm_num at h
  have hp : 1 ≤ 3 * root - 2 := by linarith [root_mem.1]
  refine ⟨by change 0 < 3 * root - 2; linarith, ?_, ?_⟩
  · linarith [Height.logHeight₁_mul_le (3 : Cubic) algebraicRoot, root_log_bound.height,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · change |Real.log (3 * root - 2)| ≤ 60
    rw [abs_of_nonneg (Real.log_nonneg hp)]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hp), root_mem.2]

private structure Blocks (n b : ℕ) where
  a : ℕ
  d : ℕ
  l : ℕ
  m : ℕ
  ha : 1 ≤ a
  hab : a < b
  hdb : d < b
  hl : 1 ≤ l
  hm : 1 ≤ m
  distinct : a ≠ d
  eqn : (b - 1) * narayanaCowsSequence n =
    a * (b ^ l - 1) * b ^ m + d * (b ^ m - 1)

private def Blocks.prefix {n b : ℕ} (w : Blocks n b) := w.a * (b ^ w.l - 1) + w.d

private lemma Blocks.prefix_eq {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) :
    (w.prefix : ℝ) = w.a * ((b : ℝ) ^ w.l - 1) + w.d := by
  unfold Blocks.prefix
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < b))]
  rfl

private lemma Blocks.eq_real {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) :
    ((b : ℝ) - 1) * narayanaCowsSequence n + w.d = w.prefix * (b : ℝ) ^ w.m := by
  have h := congrArg (Nat.cast : ℕ → ℝ) w.eqn
  have hp (k : ℕ) : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub (hp _)] at h
  rw [w.prefix_eq hb]
  linarith only [h]

private lemma Blocks.prefix_pos {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) : 1 ≤ w.prefix := by
  have hp : b ≤ b ^ w.l := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) w.hl
  have h := Nat.mul_pos w.ha (show 0 < b ^ w.l - 1 by omega)
  unfold Blocks.prefix
  omega

private lemma Blocks.prefix_log {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) (hb' : b ≤ 9) :
    LogBound embed (w.prefix : Cubic) (16 * (w.l + 1 : ℝ)) := by
  apply (nat_log_bound (w.prefix_pos hb)).mono
  have hp : 0 < (w.prefix : ℝ) := by exact_mod_cast w.prefix_pos hb
  have hbp : 0 < (b : ℝ) := by positivity
  have hbpw : 1 ≤ b ^ w.l := Nat.one_le_pow _ _ (by omega)
  have he : w.prefix ≤ b ^ (w.l + 1) := by
    unfold Blocks.prefix
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (b ^ w.l - 1) w.hab.le, Nat.sub_add_cancel hbpw,
      w.hdb.le]
  have h := Real.log_le_log hp (show (w.prefix : ℝ) ≤ (b : ℝ) ^ (w.l + 1) by exact_mod_cast he)
  rw [Real.log_pow] at h
  have hb9 : (b : ℝ) ≤ 3 ^ 2 := by norm_num; exact_mod_cast hb'
  have hlog := Real.log_le_log hbp hb9
  rw [Real.log_pow] at hlog
  norm_num at hlog
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_left (show Real.log b ≤ 4 by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ))])
    (show 0 ≤ (w.l : ℝ) + 1 by positivity)]

private lemma Blocks.length_le {n b : ℕ} (w : Blocks n b) (hn : 1 ≤ n) (hb : 2 ≤ b) :
    w.l + w.m ≤ n := by
  have h := (narayanaCowsSequence_concat_log_bounds root_cube hb hn w.ha w.hab w.hdb
    w.hl w.hm w.distinct w.eqn).1
  have hα : 0 < Real.log root := Real.log_pos (by linarith [root_mem.1])
  have hlog : Real.log root ≤ Real.log b :=
    Real.log_le_log (by linarith [root_mem.1])
      (by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        linarith [root_mem.2])
  have hl : 1 ≤ w.l + w.m := by have := w.hl; omega
  have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((w.l + w.m - 1 : ℕ) : ℝ) by positivity)
  push_cast [Nat.cast_sub hl] at h hu
  by_contra! hlt
  have hnm : (n : ℝ) ≤ (w.l : ℝ) + w.m := by exact_mod_cast hlt.le
  nlinarith [mul_le_mul_of_nonneg_right hnm hα.le]

private lemma dominant_ne_ratio {n b : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b) (v : ℕ) :
    ((b : ℝ) - 1) * (coefficient * root ^ n) ≠ v := by
  intro e
  apply dominant_irrational hn ((v : ℚ) / (b - 1 : ℚ))
  push_cast
  apply (eq_div_iff (show (b : ℝ) - 1 ≠ 0 by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith)).mpr
  linarith

private lemma Blocks.leading_error {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) (hb9 : b ≤ 9) :
    |((b : ℝ) - 1) * coefficient * root ^ n / (w.a * (b : ℝ) ^ (w.l + w.m)) - 1| ≤
      Real.exp (-(w.l * Real.log b - Real.log 32)) := by
  have ha : 1 ≤ (w.a : ℝ) := by exact_mod_cast w.ha
  have hd : (w.d : ℝ) ≤ 9 := by exact_mod_cast w.hdb.le.trans hb9
  have ha9 : (w.a : ℝ) ≤ 9 := by exact_mod_cast w.hab.le.trans hb9
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb9' : (b : ℝ) ≤ 9 := by exact_mod_cast hb9
  have hpow : 1 ≤ (b : ℝ) ^ w.m := one_le_pow₀ (by linarith)
  have h₁ := w.eq_real hb
  rw [w.prefix_eq hb] at h₁
  have he : ((b : ℝ) - 1) * coefficient * root ^ n - w.a * (b : ℝ) ^ (w.l + w.m) =
      (w.d - w.a : ℝ) * (b : ℝ) ^ w.m - w.d - (b - 1) * remainder n := by
    rw [pow_add, remainder]
    linear_combination h₁
  have hneg : |((b : ℝ) - 1) * remainder n| ≤ 16 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b : ℝ) - 1)]
    exact (mul_le_mul (by linarith : (b : ℝ) - 1 ≤ 8) (remainder_abs n)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 := abs_sub ((w.d - w.a : ℝ) * (b : ℝ) ^ w.m - w.d) ((b - 1) * remainder n)
  have h3 := abs_sub ((w.d - w.a : ℝ) * (b : ℝ) ^ w.m) w.d
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ w.m),
    abs_of_nonneg (by positivity : 0 ≤ (w.d : ℝ))] at h3
  have hbd' : |((b : ℝ) - 1) * coefficient * root ^ n - w.a * (b : ℝ) ^ (w.l + w.m)| ≤
      32 * (b : ℝ) ^ w.m := by
    rw [he]
    have hd8 : (w.d : ℝ) ≤ 8 := by exact_mod_cast (show w.d ≤ 8 by have := w.hdb; omega)
    have hδ8 : |(w.d : ℝ) - w.a| ≤ 8 := by
      have ha8 : (w.a : ℝ) ≤ 8 := by exact_mod_cast (show w.a ≤ 8 by have := w.hab; omega)
      rw [abs_le]
      constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_right hδ8 (show 0 ≤ (b : ℝ) ^ w.m by positivity)]
  have den : 0 < (w.a : ℝ) * (b : ℝ) ^ (w.l + w.m) := by positivity
  have hexp : Real.exp (-(w.l * Real.log b - Real.log 32)) = 32 / (b : ℝ) ^ w.l := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num), ← Real.log_pow,
      Real.exp_log (by positivity)]
  rw [hexp, div_sub_one den.ne', abs_div, abs_of_pos den, div_le_div_iff₀ den (by positivity)]
  rw [pow_add] at hbd' ⊢
  nlinarith [mul_le_mul_of_nonneg_right hbd' (show 0 ≤ (b : ℝ) ^ w.l by positivity),
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (b : ℝ) ^ w.l * b ^ w.m by positivity)]

private lemma Blocks.total_error {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) (hb9 : b ≤ 9) :
    |w.prefix * (b : ℝ) ^ w.m / (((b : ℝ) - 1) * coefficient * root ^ n) - 1| ≤
      Real.exp (-(n * Real.log root - Real.log 64)) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb9' : (b : ℝ) ≤ 9 := by exact_mod_cast hb9
  have hd : (w.d : ℝ) ≤ 9 := by exact_mod_cast w.hdb.le.trans hb9
  have hc : 2 / 5 ≤ coefficient := coefficient_mem.1
  have hp : 0 < root := by linarith [root_mem.1]
  have den : 0 < ((b : ℝ) - 1) * coefficient * root ^ n :=
    mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hp _)
  have he : (w.prefix : ℝ) * (b : ℝ) ^ w.m - (b - 1) * coefficient * root ^ n =
      ((b : ℝ) - 1) * remainder n + w.d := by
    rw [← w.eq_real hb, remainder]
    ring
  have hbound : |((b : ℝ) - 1) * remainder n + w.d| ≤ 25 := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (b : ℝ) - 1 by linarith), abs_of_nonneg (by positivity :
      0 ≤ (w.d : ℝ))]
    linarith [mul_le_mul (show (b : ℝ) - 1 ≤ 8 by linarith) (remainder_abs n)
      (abs_nonneg _) (by norm_num)]
  rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num), ← Real.log_pow,
      Real.exp_log (by positivity),
    div_sub_one den.ne', abs_div, abs_of_pos den, he, div_le_div_iff₀ den (pow_pos hp _)]
  have h := mul_le_mul (show (1 : ℝ) ≤ (b : ℝ) - 1 by linarith) hc (by norm_num) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h (pow_pos hp n).le,
    mul_le_mul_of_nonneg_right hbound (pow_pos hp n).le, pow_pos hp n]

private lemma cutoff_of_separation {n l : ℕ} (hn : 10000 < n)
    (h₁ : ∀ Q : ℕ, 100 ≤ Q →
      (l : ℝ) ≤ 10 ^ 24 * (1 + Real.log (2 * (n : ℝ))) * ((Q : ℝ) ^ 2 + n / Q))
    (h₂ : ∀ Q : ℕ, 100 ≤ Q →
      (n : ℝ) ≤ 10 ^ 24 * (1 + Real.log (2 * (n : ℝ))) *
        (Q * (l : ℝ) + (Q : ℝ) ^ 2 + n / Q)) : n < 2 ^ 900 := by
  have hn' : (10000 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hlog : 2 ≤ Real.log n := by
    have h : Real.exp 2 ≤ (n : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_self_le_mul_self (Real.exp_pos (1 : ℝ)).le Real.exp_one_lt_three.le]
    exact (Real.le_log_iff_exp_le hn₀).mpr h
  let U := ⌈10 ^ 24 * (1 + Real.log (2 * (n : ℝ)))⌉₊
  have hlog2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) hn₀.ne'
  have hU := Nat.le_ceil (10 ^ 24 * (1 + Real.log (2 * (n : ℝ))))
  change _ ≤ (U : ℝ) at hU
  have hund : 100 ≤ U := by
    have : (100 : ℝ) ≤ U := by
      linarith [Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))]
    exact_mod_cast this
  have hu : 1 ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
  have hu₀ : (0 : ℝ) < U := by linarith
  have ub : (U : ℝ) ≤ 10 ^ 25 * Real.log n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10 ^ 24 * (1 + Real.log (2 * (n : ℝ))) by
      rw [hlog2]; nlinarith [Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))])
    change (U : ℝ) < _ at h
    rw [hlog2] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have b₁ := h₁ (100 * U ^ 3) (by nlinarith [Nat.one_le_pow 3 U (by omega)])
  have b₂ := h₂ (4 * U) (by omega)
  push_cast at b₁ b₂
  have bu₁ := b₁.trans (mul_le_mul_of_nonneg_right hU (by positivity))
  have bu₂ := b₂.trans (mul_le_mul_of_nonneg_right hU (by positivity))
  have eq₁ : (U : ℝ) * ((100 * U ^ 3) ^ 2 + n / (100 * U ^ 3)) =
      10000 * U ^ 7 + n / (100 * (U : ℝ) ^ 2) := by field_simp; ring
  have eq₂ : (U : ℝ) * (4 * U * l + (4 * U) ^ 2 + n / (4 * U)) =
      4 * (U : ℝ) ^ 2 * l + 16 * U ^ 3 + n / 4 := by field_simp; ring
  rw [eq₁] at bu₁
  rw [eq₂] at bu₂
  have tmp := mul_le_mul_of_nonneg_left bu₁ (show 0 ≤ 4 * (U : ℝ) ^ 2 by positivity)
  have eq₃ : 4 * (U : ℝ) ^ 2 * (10000 * U ^ 7 + n / (100 * U ^ 2)) =
      40000 * U ^ 9 + n / 25 := by field_simp; ring
  rw [eq₃] at tmp
  have hN : (n : ℝ) ≤ 10 ^ 6 * U ^ 9 := by
    nlinarith [pow_le_pow_right₀ hu (by decide : 3 ≤ 9)]
  have hN' := hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀.le ub 9) (by norm_num))
  have hp : 0 < Real.log n ^ (9 : ℕ) := by positivity
  have hH : (n : ℝ) / (Real.log n) ^ (9 : ℝ) < 10 ^ 235 := by
    rw [show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
    apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_pos (show (0 : ℝ) < 10 ^ 235 - 10 ^ 231 by norm_num) hp]
  have h := lt_two_rpow_mul_mul_log_rpow (by norm_num : (1 : ℝ) ≤ 9)
    (H := (10 : ℝ) ^ 235) (L := (n : ℝ)) (by norm_num) hH
  have hlog10 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (10 : ℝ))
  simp only [Real.rpow_ofNat, Real.log_pow, Nat.cast_ofNat] at h
  have hsm : 235 * Real.log 10 ≤ 2500 := by linarith
  have hp9 := pow_le_pow_left₀ (show 0 ≤ 235 * Real.log 10 by positivity) hsm 9
  have h' : (n : ℝ) < 2 ^ 900 := by
    refine h.trans_le ?_
    calc
      _ ≤ 2 ^ 9 * (10 : ℝ) ^ 235 * 2500 ^ 9 := by gcongr
      _ ≤ _ := by
        exact_mod_cast (show 2 ^ 9 * 10 ^ 235 * 2500 ^ 9 ≤ 2 ^ 900 by decide +kernel)
  exact_mod_cast h'

private lemma Blocks.index_lt {n b : ℕ} (w : Blocks n b) (hn : 10000 < n)
    (hb : 2 ≤ b) (hb9 : b ≤ 9) : n < 2 ^ 900 := by
  have hbn : 1 ≤ b - 1 := by omega
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : (0 : ℝ) < b := by linarith
  have hbn' : (b : ℝ) - 1 ≠ 0 := by linarith
  have hc : 0 < coefficient := lt_of_lt_of_le (by norm_num) coefficient_mem.1
  have hc' : 3 * root - 2 ≠ 0 := by linarith [root_mem.1]
  have hα : 0 < root := by linarith [root_mem.1]
  have ha : (0 : ℝ) < w.a := by exact_mod_cast w.ha
  have hL := w.length_le (by omega) hb
  have hd := cubic_degree.le
  have hbB := small_nat_log_bound (m := b) (by omega) hb9
  let v : Cubic := (3 * algebraicRoot - 2) * (↑(b - 1) : Cubic)⁻¹
  have hv := denominator_log_bound.mul ((small_nat_log_bound hbn (by omega : b - 1 ≤ 9)).inv)
  change LogBound embed v (60 + 16) at hv
  have he : embed v = (3 * root - 2) / ((b : ℝ) - 1) := by
    simp only [v, map_mul, map_sub, map_inv₀, map_natCast, map_ofNat]
    change (3 * root - 2) * (↑(b - 1) : ℝ)⁻¹ = _
    simp [Nat.cast_sub (by omega : 1 ≤ b), div_eq_mul_inv]
  have hlogb : 1 / 4 ≤ Real.log b := by
    have h := Real.one_sub_inv_le_log_of_pos hbp
    have i := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hb'
    norm_num at i
    linarith
  have hlogα : 1 / 4 ≤ Real.log root := by
    have h := Real.one_sub_inv_le_log_of_pos hα
    have i := inv_anti₀ (by norm_num : (0 : ℝ) < 146 / 100) root_mem.1
    norm_num at i
    linarith
  have hlogn : 1 ≤ 1 + Real.log (2 * (n : ℝ)) := by
    have h : (1 : ℝ) ≤ 2 * n := by exact_mod_cast (show 1 ≤ 2 * n by omega)
    linarith [Real.log_nonneg h]
  apply cutoff_of_separation hn
  · intro Q hQ
    have hQ' : 100 ≤ (Q : ℝ) := by exact_mod_cast hQ
    let z := ((w.a : Cubic) * v)⁻¹
    have hz : LogBound embed z 100 :=
      (((small_nat_log_bound w.ha (w.hab.le.trans hb9)).mul hv).inv).mono (by norm_num)
    have e : embed z * embed algebraicRoot ^ n / embed (b : Cubic) ^ (w.l + w.m) =
        ((b : ℝ) - 1) * coefficient * root ^ n / (w.a * (b : ℝ) ^ (w.l + w.m)) := by
      simp only [z, map_inv₀, map_mul, map_natCast, he]
      change _ * root ^ n / _ = _
      unfold coefficient
      field_simp
    have hne := dominant_ne_ratio (by omega : 2 ≤ n) hb (w.a * b ^ (w.l + w.m))
    push_cast at hne
    have hl := separation root_log_bound hbB hz hd (by omega : 0 < n)
      (show w.l + w.m ≤ 2 * n by omega) (by omega : 0 < Q)
      (by rw [e, ne_eq, div_eq_iff (by positivity)]; simpa [mul_assoc] using hne)
      (by rw [e]; exact w.leading_error hb hb9)
    let H := 1 + Real.log (2 * (n : ℝ))
    have u : (Q : ℝ) * (100 + 1) + Q ^ 2 + n / Q ≤ 3 * ((Q : ℝ) ^ 2 + n / Q) := by
      nlinarith [mul_nonneg (show 0 ≤ (Q : ℝ) - 100 by linarith) (show 0 ≤ (Q : ℝ) by positivity),
        div_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (Q : ℝ) by positivity)]
    have hu := mul_le_mul_of_nonneg_left u (show 0 ≤ 10 ^ 19 * H by dsimp [H]; linarith)
    have hbig : 1 ≤ H * ((Q : ℝ) ^ 2 + n / Q) := by
      apply one_le_mul_of_one_le_of_one_le hlogn
      nlinarith [sq_nonneg ((Q : ℝ) - 1), div_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (show 0 ≤ (Q : ℝ) by positivity)]
    dsimp [H] at hu hbig
    nlinarith [mul_le_mul_of_nonneg_left hlogb (show 0 ≤ (w.l : ℝ) by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (32 : ℝ))]
  · intro Q hQ
    have hQ' : 100 ≤ (Q : ℝ) := by exact_mod_cast hQ
    let z := (w.prefix : Cubic) * v
    have hz : LogBound embed z (100 * (w.l + 1 : ℝ)) :=
      ((w.prefix_log hb hb9).mul hv).mono (by linarith only [show 0 ≤ (w.l : ℝ) by positivity])
    have e : embed z * embed algebraicRoot⁻¹ ^ n / embed (b : Cubic)⁻¹ ^ w.m =
        w.prefix * (b : ℝ) ^ w.m / (((b : ℝ) - 1) * coefficient * root ^ n) := by
      simp only [z, map_mul, map_inv₀, map_natCast, he, inv_pow]
      change _ * (root ^ n)⁻¹ / _ = _
      unfold coefficient
      field_simp
    have hne := dominant_ne_ratio (by omega : 2 ≤ n) hb (w.prefix * b ^ w.m)
    push_cast at hne
    have hl := separation root_log_bound.inv hbB.inv hz hd (by omega : 0 < n)
      (show w.m ≤ 2 * n by omega) (by omega : 0 < Q)
      (by rw [e, ne_eq, div_eq_iff (by positivity)]; simpa [mul_assoc] using Ne.symm hne)
      (by rw [e]; exact w.total_error hb hb9)
    let H := 1 + Real.log (2 * (n : ℝ))
    let S := Q * (w.l : ℝ) + (Q : ℝ) ^ 2 + n / Q
    have u : (Q : ℝ) * (100 * (w.l + 1 : ℝ) + 1) + Q ^ 2 + n / Q ≤ 200 * S := by
      dsimp [S]
      nlinarith [mul_nonneg (show 0 ≤ (Q : ℝ) - 100 by linarith) (show 0 ≤ (Q : ℝ) by positivity),
        div_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (Q : ℝ) by positivity),
        mul_nonneg (show 0 ≤ (Q : ℝ) by positivity) (show 0 ≤ (w.l : ℝ) by positivity)]
    have hu := mul_le_mul_of_nonneg_left u (show 0 ≤ 10 ^ 19 * H by dsimp [H]; linarith)
    have hbig : 1 ≤ H * S := by
      apply one_le_mul_of_one_le_of_one_le hlogn
      dsimp [S]
      nlinarith [sq_nonneg ((Q : ℝ) - 1), div_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (show 0 ≤ (Q : ℝ) by positivity), mul_nonneg (show 0 ≤ (Q : ℝ) by positivity)
        (show 0 ≤ (w.l : ℝ) by positivity)]
    dsimp [H, S] at hu hbig
    nlinarith [mul_le_mul_of_nonneg_left hlogα (show 0 ≤ (n : ℝ) by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (64 : ℝ))]

private abbrev Triple := ℕ × ℕ × ℕ

-- Multiply coefficient triples modulo X³ − X² − 1 to compose recurrence shifts.
private def compose (M : ℕ) (u v : Triple) : Triple :=
  let j := u.2.1 * v.2.2 + u.2.2 * v.2.1
  let k := u.2.2 * v.2.2
  ((u.1 * v.1 + j + k) % M, (u.1 * v.2.1 + u.2.1 * v.1 + k) % M,
    (u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1 + j + k) % M)

private def offset (u : Triple) (n : ℕ) :=
  u.1 * narayanaCowsSequence n + u.2.1 * narayanaCowsSequence (n + 1) +
    u.2.2 * narayanaCowsSequence (n + 2)

private def Represents (M k : ℕ) (u : Triple) : Prop :=
  ∀ j, narayanaCowsSequence (j + k) ≡ offset u j [MOD M]

private lemma compose_rep {M j k : ℕ} {u v : Triple}
    (hu : Represents M j u) (hv : Represents M k v) : Represents M (j + k) (compose M u v) := by
  intro n
  rw [← Nat.add_assoc]
  apply (hv (n + j)).trans
  let x := narayanaCowsSequence
  have h (i : ℕ) : x (n + j + i) ≡ offset u (n + i) [MOD M] := by
    simpa [x, Nat.add_right_comm] using hu (n + i)
  have h0 := (hu n).mul_left v.1
  have h1 := (h 1).mul_left v.2.1
  have h2 := (h 2).mul_left v.2.2
  apply ((h0.add h1).add h2).trans
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [offset, compose, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
  have step (i : ℕ) : (narayanaCowsSequence (i + 3) : ZMod M) =
      narayanaCowsSequence (i + 2) + (narayanaCowsSequence i : ZMod M) := Nat.cast_add ..
  rw [show n + 2 + 2 = (n + 1) + 3 by omega, step (n + 1),
    show n + 1 + 2 = n + 3 by omega, show n + 2 + 1 = n + 3 by omega, step n]
  ring

private def iter (M : ℕ) (u : Triple) : ℕ → Triple
  | 0 => (1, 0, 0)
  | k + 1 => compose M (iter M u k) u

private lemma iter_rep {M s : ℕ} {u : Triple} (hu : Represents M s u) (j : ℕ) :
    Represents M (s * j) (iter M u j) := by
  induction j with
  | zero => intro i; simp [iter, offset, Nat.ModEq]
  | succ j ih => simpa [iter, Nat.mul_succ] using compose_rep ih hu

private def generator : Triple := (0, 1, 0)

private lemma generator_rep (M : ℕ) : Represents M 1 generator := by
  intro i
  simp [generator, offset, Nat.ModEq]

private abbrev Layer := ℕ × Triple

private def layers (p M : ℕ) : ℕ → ℕ → Triple → List Layer
  | 0, _, _ => []
  | k + 1, m, u => (m, u) :: layers p M k (m * p) (iter M u p)

private def validLayer (M : ℕ) (s : Layer) : Bool :=
  M % s.1 == 0 && s.2.1 % s.1 == 1 % s.1 && s.2.2.1 % s.1 == 0 && s.2.2.2 % s.1 == 0

private lemma stable_residue {M m t : ℕ} {u : Triple} (hu : Represents M t u)
    (h : validLayer M (m, u) = true) (r k : ℕ) :
    narayanaCowsSequence (r + t * k) ≡ narayanaCowsSequence r [MOD m] := by
  simp only [validLayer, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hM, h₀⟩, h₁⟩, h₂⟩ := h
  have step (i : ℕ) : narayanaCowsSequence (i + t) ≡ narayanaCowsSequence i [MOD m] := by
    apply ((hu i).of_dvd (Nat.dvd_of_mod_eq_zero hM)).trans
    have a : u.1 ≡ 1 [MOD m] := h₀
    have b : u.2.1 ≡ 0 [MOD m] := by simpa [Nat.ModEq] using h₁
    have c : u.2.2 ≡ 0 [MOD m] := by simpa [Nat.ModEq] using h₂
    simpa [offset] using (((a.mul_right (narayanaCowsSequence i)).add
      (b.mul_right (narayanaCowsSequence (i + 1)))).add
        (c.mul_right (narayanaCowsSequence (i + 2))))
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (step _).trans ih

-- Each layer refines the index modulo the current stride by a factor of p.
private def sift (b d p M : ℕ) : List Layer → ℕ → ℕ → Triple → Bool
  | [], t, r, _ => decide (2 ^ 900 ≤ r ∨ (r ≤ 10000 ∧ 2 ^ 900 ≤ t))
  | s :: rest, t, r, v =>
    decide (2 ^ 900 ≤ r) || ((b - 1) * (v.2.1 + v.2.2) + d) % s.1 != 0 ||
      (List.range p).all fun j =>
        sift b d p M rest (t * p) (r + t * j) (compose M v (iter M s.2 j))

private lemma sift_sound {b d p M n : ℕ} (hp : 0 < p) (hn : n < 2 ^ 900)
    (hd : M ∣ (b - 1) * narayanaCowsSequence n + d) (k : ℕ) {m t r : ℕ} {u v : Triple}
    (hu : Represents M t u) (hv : Represents M r v) (hindex : ∃ i, n = r + t * i)
    (hok : (layers p M k m u).all (validLayer M) = true)
    (hc : sift b d p M (layers p M k m u) t r v = true) : n ≤ 10000 := by
  obtain ⟨i, hi⟩ := hindex
  induction k generalizing m t r u v i with
  | zero =>
    simp only [layers, sift, decide_eq_true_eq] at hc
    rcases hc with h | ⟨hr, ht⟩
    · omega
    · by_cases h : i = 0
      · simpa [hi, h] using hr
      · have := Nat.le_mul_of_pos_right t (by omega : 0 < i)
        omega
  | succ k ih =>
    simp only [layers, List.all_cons, Bool.and_eq_true] at hok
    simp only [layers, sift, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    have hM : m ∣ M := by
      have h := hok.1
      simp only [validLayer, Bool.and_eq_true, beq_iff_eq] at h
      exact Nat.dvd_of_mod_eq_zero h.1.1.1
    have he : narayanaCowsSequence n ≡ v.2.1 + v.2.2 [MOD m] := by
      rw [hi]
      apply (stable_residue hu hok.1 r i).trans
      simpa [offset, narayanaCowsSequence] using (hv 0).of_dvd hM
    have h₀ := ((he.mul_left (b - 1)).add_right d).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (hM.trans hd))
    have hj := Nat.mod_lt i hp
    have hrest := hc.resolve_left (by
      rintro (hr | hm)
      · omega
      · apply hm
        simpa [Nat.ModEq] using h₀)
    have hs := List.all_eq_true.mp hrest (i % p) (List.mem_range.mpr hj)
    apply ih (iter_rep hu p) (compose_rep hv (iter_rep hu (i % p))) hok.2 hs (i / p)
    calc
      n = r + t * (i % p + p * (i / p)) := by rw [Nat.mod_add_div, ← hi]
      _ = _ := by ring

private def suffixCheck (b p t k : ℕ) : Bool :=
  let M := p ^ k
  let u := iter M generator t
  let ls := layers p M k p u
  ls.all (validLayer M) && (List.range b).all fun d =>
    (List.range t).all fun r => sift b d p M ls t r (iter M generator r)

private lemma suffixCheck_sound {n b d p t k : ℕ} (hn : n < 2 ^ 900) (hp : 0 < p)
    (ht : 0 < t) (hd : d < b) (hv : p ^ k ∣ (b - 1) * narayanaCowsSequence n + d)
    (hc : suffixCheck b p t k = true) : n ≤ 10000 := by
  simp only [suffixCheck, Bool.and_eq_true] at hc
  have h := List.all_eq_true.mp hc.2 d (List.mem_range.mpr hd)
  have h' := List.all_eq_true.mp h (n % t) (List.mem_range.mpr (Nat.mod_lt _ ht))
  have rep (j : ℕ) := iter_rep (generator_rep (p ^ k)) j
  simp only [one_mul] at rep
  exact sift_sound hp hn hv k (rep t) (rep (n % t)) ⟨n / t, (Nat.mod_add_div ..).symm⟩ hc.1 h'

set_option maxRecDepth 8192 in
private lemma binary_suffix_check : suffixCheck 2 2 7 912 = true := by decide +kernel

private def scale : ℕ := 2 ^ 2200

private def foldWords (w : List ℕ) := w.foldl (fun x y => x * 2 ^ 128 + y) 0

private def rootFloor : ℕ := foldWords [
    0x1772fad,
    0x1ede80b462113642b48a701af80ecd7e,
    0x3089693974fdc12bb93ffa23ed897de2,
    0x49637b6043cab06ddb50ba7c2d33e342,
    0xb7541554d3a0728966c55f41938f4216,
    0x9ff1977a86cd669764fc782586392a7b,
    0x447bec2a6c155437b579a2b37315e2f9,
    0xb40e46ef81b6b9ab7f071c40bff37c7b,
    0x57be79988f1dac21cb1d28f5a7480020,
    0x614e8db4e37c3e945d436ef18d2d00db,
    0xb2f28cc3ef16a37dad753c26c0c3f9a6,
    0xb829ccbb2b5d82abd5951e44c343d6bf,
    0x7ccd916673b1928db92477b0fab71c50,
    0xd8e85157940c1edac1d3b8e9d8d90d44,
    0xd2f89a06caa8ff41f7d8919f06a29224,
    0x603b5583f1c57e5e61890214db17db4c,
    0x22c623c46296078235a16531d86d46da,
    0x255d4ef747ce24fdb10dafdf15400774]

private def denominator : ℕ → ℕ
  | 2 => foldWords [
    0x2f4df69,
    0xa7c98f92ff34c29768f63628a511ac82,
    0x70c82b5927cd9d2dfb5c31ef602c8319,
    0xd29247367392aecd50b09579567f0589,
    0x76370132400205fbe190d0f6ba2f3b4d,
    0x520c5a37576065effe7274a7b514cefb,
    0x22e47b0ccf065d1ec63164d7f1b2aa7,
    0x92e20e42607c5fbf58a1cba9de3f7aa3]
  | 3 => foldWords [
    0x773381a,
    0xd56edcad9a879e1f6109af9e32ddacfe,
    0x72643967cc10a049a2a88125fb7488f1,
    0x8d3baaea589ca0efd7e9bc66f94b5319,
    0xdc055ec44588c5678099363ff6602595,
    0x7dfccf5f021b2313846715595bb46930,
    0x9290fb4243ed0dcfcfd106acfc78e5d,
    0x6a718842cec9a813bcf1adcc10a6e1ea]
  | 4 => foldWords [
    0x2f4df69,
    0xa7c98f92ff34c29768f63628a511ac82,
    0x70c82b5927cd9d2dfb5c31ef602c8319,
    0xd29247367392aecd50b09579567f0589,
    0x76370132400205fbe190d0f6ba2f3b4d,
    0x520c5a37576065effe7274a7b514cefb,
    0x22e47b0ccf065d1ec63164d7f1b2aa7,
    0x92e20e42607c5fbf58a1cba9de3f7aa3]
  | 5 => foldWords [
    0x91e3c8d,
    0x97773af28deeed8684150ba9f1f98233,
    0x3ded7dedb18eaafd5d131b9d55e26648,
    0x633c65b75cd1410a84d46d67f37a1436,
    0xfed35107b613978779dfa17fb21b3474,
    0x14faea8067535d7130e92f52af629cd3,
    0x3fe4c083d0be9f5476daaa46c88b9e91,
    0xa7312fc3d3bfcc95536a6614adf9fdf6]
  | 6 => foldWords [
    0x1076346b,
    0x8059fe9556e5b9036b96c0ef43d4cb7a,
    0x696c0f80e58b5e1dbed738584684f3ee,
    0x359c995dd27aedbf7e2a43ae4c731dbf,
    0x297441254593532c82de7b2e011259cf,
    0x4a01d077b391ad4964044f22aec5f96e,
    0xd9e8fa528e478a9febaa73c56117229c,
    0xaa6dd15de4fe162d454b1de152ca2d41]
  | 7 => foldWords [
    0x95512d3,
    0x62651a9ee0d6f72fc6aaca6ada18fe71,
    0xc39ec751d8a4f3c97b3ba4026eacee03,
    0xb579715b1197b0676d7cbc971aea61fe,
    0x29c1d5e11898815b0b44d29e3fe2b795,
    0x72a8c507b5184e5ac947b0830f051470,
    0xf8a35da1d305b9a591888f8623880858,
    0xe7fa116f061997b89f6f3d0f4f780017]
  | 8 => foldWords [
    0x1b81c427,
    0x18637b08a4bc856931b4066c7192cebc,
    0x6f17f417ff32c774395b5a8ed8878bd,
    0xd36c00f5107ffdc03fcacaff27236528,
    0xd042babbcd0ab6022ea552041d374800,
    0xa1705419cae4120af0e3a9af51ffc887,
    0xb43a14d152a942f9d64d090362565b88,
    0xae17b1da9d57fc4badc31f906369a453]
  | 9 => foldWords [
    0x1be173a9,
    0xcde4e8935c67e47b2ea770a8d51e6be,
    0xb888317c8f01efe7d25e6c8f3f406f49,
    0x23e3be87753929199e775d7b823e6ef4,
    0x7da7c2c2b0dcd56ca51140a432bff25,
    0x36c1c3c12e3955ee073bae9076afeda1,
    0x2f36a841de8d2337e81e757b0b65b1d0,
    0xfbd290de1f66a54ca74056e2ba4b3593]
  | _ => 1

private structure Mantissa where
  lo : ℕ
  hi : ℕ
  exponent : ℤ

private def Mantissa.bounds (v : Mantissa) (b : ℕ) (x : ℝ) : Prop :=
  v.lo * (b : ℝ) ^ v.exponent ≤ scale * x ∧ scale * x ≤ v.hi * (b : ℝ) ^ v.exponent

private lemma scale_pos : 0 < scale := by decide +kernel

private def rounded (L H D : ℕ) (e : ℤ) : Mantissa := ⟨L / D, H / D + 1, e⟩

private lemma rounded_bounds {L H D b : ℕ} {x : ℝ} {e : ℤ} (hb : 0 < b) (hd : 0 < D)
    (h1 : L * (b : ℝ) ^ e ≤ D * (scale * x)) (h2 : D * (scale * x) ≤ H * (b : ℝ) ^ e) :
    (rounded L H D e).bounds b x := by
  have h₁ : ((L / D : ℕ) : ℝ) * D ≤ L := by exact_mod_cast Nat.div_mul_le_self L D
  have h₂ : (H : ℝ) ≤ ((H / D : ℕ) + 1 : ℝ) * D := by
    exact_mod_cast (Nat.lt_mul_div_succ H hd).le.trans_eq (Nat.mul_comm ..)
  have ht : 0 ≤ (b : ℝ) ^ e := (zpow_pos (by exact_mod_cast hb) e).le
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  constructor
  · apply le_of_mul_le_mul_left (a := (D : ℝ)) _ hd'
    change D * (((L / D : ℕ) : ℝ) * (b : ℝ) ^ e) ≤ _
    nlinarith only [h1, mul_le_mul_of_nonneg_right h₁ ht]
  · apply le_of_mul_le_mul_left (a := (D : ℝ)) _ hd'
    change _ ≤ D * (↑(H / D + 1 : ℕ) * (b : ℝ) ^ e)
    push_cast
    nlinarith only [h2, mul_le_mul_of_nonneg_right h₂ ht]

-- Round both endpoints outwards and keep a separate base-b exponent.
private def normalized (b L H : ℕ) (e : ℤ) : Mantissa :=
  if L < scale ^ 2 then rounded (L * b) (H * b) scale (e - 1)
  else if b * scale ^ 2 ≤ L then rounded L H (scale * b) (e + 1)
  else rounded L H scale e

private lemma normalized_bounds {b L H : ℕ} {e : ℤ} {x : ℝ} (hb : 0 < b)
    (h₁ : L * (b : ℝ) ^ e ≤ scale * (scale * x))
    (h₂ : scale * (scale * x) ≤ H * (b : ℝ) ^ e) : (normalized b L H e).bounds b x := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  unfold normalized
  split
  · apply rounded_bounds hb scale_pos
    · rw [Nat.cast_mul, zpow_sub₀ hb'.ne', zpow_one]
      field_simp
      nlinarith only [h₁]
    · rw [Nat.cast_mul, zpow_sub₀ hb'.ne', zpow_one]
      field_simp
      nlinarith only [h₂]
  split
  · apply rounded_bounds hb (Nat.mul_pos scale_pos hb)
    · rw [zpow_add₀ hb'.ne', zpow_one, Nat.cast_mul]
      nlinarith only [mul_le_mul_of_nonneg_right h₁ hb'.le]
    · rw [zpow_add₀ hb'.ne', zpow_one, Nat.cast_mul]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ hb'.le]
  · exact rounded_bounds hb scale_pos h₁ h₂

private def mantissaMul (b : ℕ) (v w : Mantissa) :=
  normalized b (v.lo * w.lo) (v.hi * w.hi) (v.exponent + w.exponent)

private lemma mul_bounds {b : ℕ} {v w : Mantissa} {x y : ℝ} (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : v.bounds b x) (hw : w.bounds b y) :
    (mantissaMul b v w).bounds b (x * y) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply normalized_bounds hb
  · rw [Nat.cast_mul, zpow_add₀ hb'.ne']
    nlinarith only [mul_le_mul hv.1 hw.1 (by positivity) (by positivity)]
  · rw [Nat.cast_mul, zpow_add₀ hb'.ne']
    nlinarith only [mul_le_mul hv.2 hw.2 (by positivity) (by positivity)]

private def mantissaPow (b : ℕ) (v : Mantissa) : ℕ → ℕ → Mantissa
  | 0, _ => ⟨scale, scale, 0⟩
  | t + 1, k =>
    if k = 0 then ⟨scale, scale, 0⟩
    else
      let u := mantissaPow b v t (k / 2)
      let s := mantissaMul b u u
      if k % 2 = 0 then s else mantissaMul b s v

private lemma pow_bounds {b : ℕ} {v : Mantissa} {x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (hv : v.bounds b x) (t k : ℕ) (hk : k < 2 ^ t) : (mantissaPow b v t k).bounds b (x ^ k) := by
  have oneBox : (⟨scale, scale, 0⟩ : Mantissa).bounds b 1 := by
    change _ * (b : ℝ) ^ (0 : ℤ) ≤ _ * 1 ∧ _ * 1 ≤ _ * (b : ℝ) ^ (0 : ℤ)
    simp only [zpow_zero, mul_one, le_refl, and_self]
  induction t generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simpa only [mantissaPow, pow_zero] using oneBox
  | succ t ih =>
    by_cases hk₀ : k = 0
    · subst k
      rw [mantissaPow, ite_eq_left rfl, pow_zero]
      exact oneBox
    rw [mantissaPow, ite_eq_right hk₀]
    have hhalf := ih (k / 2) (by rw [pow_succ] at hk; omega)
    have hsq := mul_bounds hb (pow_nonneg hx _) (pow_nonneg hx _) hhalf hhalf
    split
    · convert hsq using 1
      rw [← pow_add]
      congr 1
      omega
    · convert mul_bounds hb (mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)) hx hsq hv using 1
      rw [← pow_add, ← pow_succ]
      congr 1
      omega

private def rootBox : Mantissa := ⟨rootFloor, rootFloor + 1, 0⟩

private lemma scaled_root {S F : ℕ} (hS₀ : 0 < S) (hS : S ≤ F)
    (hL : F ^ 2 * (F - S) < S ^ 3) (hH : S ^ 3 < (F + 1) ^ 2 * (F + 1 - S)) :
    (F : ℝ) ≤ S * root ∧ S * root ≤ (F + 1 : ℝ) := by
  have h1 : (S : ℝ) ≤ F := by exact_mod_cast hS
  have hlo : (F : ℝ) ^ 2 * (F - S : ℝ) < (S : ℝ) ^ 3 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hS] using
      (show ((F ^ 2 * (F - S) : ℕ) : ℝ) < ↑(S ^ 3 : ℕ) by exact_mod_cast hL)
  have hhi : (S : ℝ) ^ 3 < (F + 1 : ℝ) ^ 2 * (F + 1 - S) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : S ≤ F + 1),
      Nat.cast_add, Nat.cast_one] using
      (show (↑(S ^ 3 : ℕ) : ℝ) < ↑((F + 1) ^ 2 * (F + 1 - S) : ℕ) by exact_mod_cast hH)
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS₀
  have hα : 1 ≤ root := by linarith [root_mem.1]
  have he : (S * root : ℝ) ^ 2 * (S * root - S) = (S : ℝ) ^ 3 := by
    linear_combination (S : ℝ) ^ 3 * root_cube
  constructor
  · by_contra! h
    have hsr := mul_le_mul_of_nonneg_left hα hs.le
    have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) h.le 2)
      (sub_le_sub_right h.le (S : ℝ)) (by linarith) (sq_nonneg _)
    linarith only [hm, he, hlo]
  · by_contra! h
    have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) h.le 2)
      (sub_le_sub_right h.le (S : ℝ)) (by linarith) (sq_nonneg _)
    linarith only [hm, he, hhi]

private lemma root_box_bounds (b : ℕ) : rootBox.bounds b root := by
  change _ * (b : ℝ) ^ (0 : ℤ) ≤ _ ∧ _ ≤ ↑(rootFloor + 1 : ℕ) * (b : ℝ) ^ (0 : ℤ)
  simp only [zpow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  exact scaled_root scale_pos (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def ratioInterval (S F b a : ℕ) : Mantissa :=
  let P := (b - 1) * S ^ 2
  ⟨P / (a * (3 * (F + 1) - 2 * S)), P / (a * (3 * F - 2 * S)) + 1, 0⟩

private def ratioBox := ratioInterval scale rootFloor

private lemma ratio_interval_bounds {S F a b : ℕ} (hs : S ≤ F) (hs' : 0 < S)
    (h₁ : (F : ℝ) ≤ S * root) (h₂ : (S : ℝ) * root ≤ F + 1)
    (hb : 2 ≤ b) (ha : 1 ≤ a) :
    ((ratioInterval S F b a).lo : ℝ) ≤ S * (((b : ℝ) - 1) * coefficient / a) ∧
      S * (((b : ℝ) - 1) * coefficient / a) ≤ (ratioInterval S F b a).hi := by
  let D := a * (3 * F - 2 * S)
  let E := a * (3 * (F + 1) - 2 * S)
  let P := (b - 1) * S ^ 2
  let z := (a : ℝ) * (3 * root - 2)
  have hd : 0 < D := Nat.mul_pos ha (by omega)
  have he : 0 < E := Nat.mul_pos ha (by omega)
  have hd' : (D : ℝ) = a * (3 * (F : ℝ) - 2 * S) := by
    simp [D, Nat.cast_sub (by omega : 2 * S ≤ 3 * F)]
  have he' : (E : ℝ) = a * (3 * (F + 1 : ℝ) - 2 * S) := by
    simp [E, Nat.cast_sub (by omega : 2 * S ≤ 3 * (F + 1))]
  have hP : (P : ℝ) = ((b : ℝ) - 1) * S ^ 2 := by simp [P, Nat.cast_sub (by omega : 1 ≤ b)]
  have lo : (D : ℝ) ≤ S * z := by
    rw [hd']; dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)]
  have hi : (S : ℝ) * z ≤ E := by
    rw [he']; dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg a)]
  have hz : 0 < z := mul_pos (by exact_mod_cast ha) (by linarith [root_mem.1])
  have hq : ((P / E : ℕ) : ℝ) * E ≤ P := by exact_mod_cast Nat.div_mul_le_self P E
  have hr : (P : ℝ) ≤ ((P / D : ℕ) + 1 : ℝ) * D := by
    exact_mod_cast (Nat.lt_mul_div_succ P hd).le.trans_eq (Nat.mul_comm ..)
  have eq : ((b : ℝ) - 1) * coefficient / a = (b - 1 : ℝ) / z := by
    unfold coefficient z
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  rw [eq]
  change ((P / E : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((P / D + 1 : ℕ) : ℝ)
  rw [← mul_div_assoc, le_div_iff₀ hz, div_le_iff₀ hz]
  have posS : (0 : ℝ) < S := by exact_mod_cast hs'
  constructor
  · apply le_of_mul_le_mul_left (a := (S : ℝ)) _ posS
    rw [hP] at hq
    nlinarith only [hq, mul_le_mul_of_nonneg_left hi (show 0 ≤ ((P / E : ℕ) : ℝ) by positivity)]
  · apply le_of_mul_le_mul_left (a := (S : ℝ)) _ posS
    push_cast
    rw [hP] at hr
    nlinarith only [hr, mul_le_mul_of_nonneg_left lo (show 0 ≤ ((P / D : ℕ) : ℝ) + 1 by positivity)]

private lemma ratio_box_bounds {a b : ℕ} (hb : 2 ≤ b) (ha : 1 ≤ a) :
    (ratioBox b a).bounds b (((b : ℝ) - 1) * coefficient / a) := by
  have ⟨h₁, h₂⟩ := root_box_bounds b
  change (rootFloor : ℝ) * (b : ℝ) ^ (0 : ℤ) ≤ _ at h₁
  change _ ≤ ↑(rootFloor + 1 : ℕ) * (b : ℝ) ^ (0 : ℤ) at h₂
  simp only [zpow_zero, mul_one, Nat.cast_add, Nat.cast_one] at h₁ h₂
  change _ * (b : ℝ) ^ (0 : ℤ) ≤ _ ∧ _ ≤ _ * (b : ℝ) ^ (0 : ℤ)
  simp only [zpow_zero, mul_one]
  exact ratio_interval_bounds (by decide +kernel) scale_pos h₁ h₂ hb ha

private def adjust (b : ℕ) (u : Mantissa) : ℕ := if (b + 1) * scale < 2 * u.lo then 1 else 0

private def precision : ℕ := 1000000 * 2 ^ 900

private def leadingCheck (b a : ℕ) : Prop :=
  let q := denominator b
  let u := mantissaPow b rootBox 951 q
  let v := mantissaPow b (ratioBox b a) 951 q
  let D := scale * b ^ adjust b u
  q ≤ 2 ^ 950 ∧ (precision - 1) * D ≤ precision * u.lo ∧
    precision * u.hi ≤ (precision + 1) * D ∧ 1001 * scale ≤ 1000 * v.lo ∧
    1000 * v.hi ≤ (999 * b) * scale

private instance (b a : ℕ) : Decidable (leadingCheck b a) := by
  unfold leadingCheck
  infer_instance

set_option maxRecDepth 8192 in
private lemma leading_checks {b a : ℕ} (hb : 2 ≤ b) (hb9 : b ≤ 9) (ha : 1 ≤ a) (hab : a < b) :
    leadingCheck b a := by
  have h : ∀ b : Fin 10, ∀ a : Fin 9, 2 ≤ b.val → 1 ≤ a.val → a.val < b.val →
      leadingCheck b.val a.val := by decide +kernel
  exact h ⟨b, by omega⟩ ⟨a, by omega⟩ hb ha hab

private lemma relative_bounds {b j L H D : ℕ} {x : ℝ} {v : Mantissa} (hb : 0 < b) (hd : 0 < D)
    (hv : v.bounds b x) (hl : L * (scale * b ^ j) ≤ D * v.lo)
    (hh : D * v.hi ≤ H * (scale * b ^ j)) :
    (L : ℝ) / D ≤ x / (b : ℝ) ^ (v.exponent + (j : ℤ)) ∧
      x / (b : ℝ) ^ (v.exponent + (j : ℤ)) ≤ (H : ℝ) / D := by
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have ht := zpow_pos hb' v.exponent
  have h₁ : (L : ℝ) * (scale * (b : ℝ) ^ j) ≤ D * v.lo := by exact_mod_cast hl
  have h₂ : (D : ℝ) * v.hi ≤ H * (scale * (b : ℝ) ^ j) := by exact_mod_cast hh
  rw [zpow_add₀ hb'.ne', zpow_natCast, div_le_div_iff₀ hd' (by positivity),
    div_le_div_iff₀ (by positivity) hd']
  constructor
  · apply le_of_mul_le_mul_left (a := (scale : ℝ)) _ hs
    nlinarith only [mul_le_mul_of_nonneg_right h₁ ht.le, mul_le_mul_of_nonneg_left hv.1 hd'.le]
  · apply le_of_mul_le_mul_left (a := (scale : ℝ)) _ hs
    nlinarith only [mul_le_mul_of_nonneg_right h₂ ht.le, mul_le_mul_of_nonneg_left hv.2 hd'.le]

private lemma close_log {x δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hx : |x - 1| ≤ δ) :
    |Real.log x| ≤ 2 * δ := by
  obtain ⟨hl, hh⟩ := abs_le.mp hx
  have hpos : 0 < x := by linarith
  have hinv : x⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - δ ≤ x by linarith)
      (show 0 ≤ 1 + 2 * δ by linarith), mul_nonneg hδ (sub_nonneg.mpr hhalf)]
  rw [abs_le]
  constructor <;> linarith [Real.log_le_sub_one_of_pos hpos, Real.one_sub_inv_le_log_of_pos hpos]

-- One denominator gives a near-integral log of the root and separates the digit ratio.
private lemma separated_logs {a b : ℕ} (hb : 2 ≤ b) (hb9 : b ≤ 9) (ha : 1 ≤ a) (hab : a < b) :
    let q := denominator b
    let z := ((b : ℝ) - 1) * coefficient / a
    q ≤ 2 ^ 950 ∧ ∃ p : ℤ, |q * Real.log root - p * Real.log b| ≤ 2 / (precision : ℝ) ∧
      ∀ k : ℤ, 1 / 2000 ≤ |q * Real.log z - k * Real.log b| := by
  let q := denominator b
  let z := ((b : ℝ) - 1) * coefficient / a
  let u := mantissaPow b rootBox 951 q
  let v := mantissaPow b (ratioBox b a) 951 q
  let j := adjust b u
  let p : ℤ := u.exponent + j
  obtain ⟨hq, hL, hH, h₁, h₂⟩ := leading_checks hb hb9 ha hab
  have hq' : q < 2 ^ 951 := lt_of_le_of_lt hq (by decide +kernel)
  have hα : 0 < root := by linarith [root_mem.1]
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by linarith
  have hz : 0 < z := div_pos (mul_pos (by linarith) (by linarith [coefficient_mem.1]))
    (by exact_mod_cast ha)
  have hS : (2 : ℝ) ≤ precision := by exact_mod_cast (show 2 ≤ precision by decide +kernel)
  have hpr : 0 < precision := by decide +kernel
  have hp := relative_bounds hb₀ hpr
    (pow_bounds hb₀ hα.le (root_box_bounds b) 951 q hq') hL hH
  change (↑(precision - 1) : ℝ) / precision ≤ root ^ q / (b : ℝ) ^ p ∧
    root ^ q / (b : ℝ) ^ p ≤ ↑(precision + 1) / precision at hp
  have hδ : |root ^ q / (b : ℝ) ^ p - 1| ≤ 1 / precision := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ precision)] at hp
    rw [abs_le]
    constructor <;> linarith [sub_div (precision : ℝ) 1 precision,
      add_div (precision : ℝ) 1 precision, div_self (by linarith : (precision : ℝ) ≠ 0)]
  have hroot := close_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith)) hδ
  rw [Real.log_div (pow_pos hα _).ne' (zpow_pos hbR _).ne', Real.log_pow, Real.log_zpow] at hroot
  refine ⟨hq, p, by simpa only [mul_one_div] using hroot, ?_⟩
  have hc := relative_bounds (v := v) (j := 0) hb₀ (by decide : 0 < 1000)
    (pow_bounds hb₀ hz.le (ratio_box_bounds hb ha) 951 q hq') (by simpa using h₁)
    (by simpa using h₂)
  let y := z ^ q / (b : ℝ) ^ v.exponent
  have hlo : (1001 : ℝ) / 1000 ≤ y := by simpa [y] using hc.1
  have hhi : y ≤ (999 * (b : ℝ)) / 1000 := by simpa [y] using hc.2
  have hy : 0 < y := by linarith
  have hlogY : Real.log y = q * Real.log z - v.exponent * Real.log b := by
    dsimp only [y]
    rw [Real.log_div (pow_pos hz _).ne' (zpow_pos hbR _).ne', Real.log_pow, Real.log_zpow]
  have hlogB : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  intro k
  by_cases hk : k ≤ v.exponent
  · have hi := inv_anti₀ (by norm_num : 0 < (1001 : ℝ) / 1000) hlo
    norm_num at hi
    have hh := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ v.exponent by exact_mod_cast hk) hlogB
    apply le_trans _ (le_abs_self _)
    linarith only [hlogY, hi, hh, Real.one_sub_inv_le_log_of_pos hy]
  · have hk' : (v.exponent : ℝ) + 1 ≤ k := by exact_mod_cast (show v.exponent + 1 ≤ k by omega)
    have h := Real.log_le_sub_one_of_pos (div_pos hy hbR)
    rw [Real.log_div hy.ne' hbR.ne'] at h
    have hfrac : y / b ≤ 999 / 1000 := (div_le_iff₀ hbR).mpr (by linarith)
    apply le_trans _ (neg_le_abs _)
    linarith only [hlogY, h, hfrac, mul_le_mul_of_nonneg_right hk' hlogB]

private lemma Blocks.leading_small {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) (hb9 : b ≤ 9)
    (hn : n < 2 ^ 900) : b ^ w.l < 2 ^ 1000 := by
  by_contra! hbig
  let q := denominator b
  let z := ((b : ℝ) - 1) * coefficient / w.a
  let G := z * root ^ n / (b : ℝ) ^ (w.l + w.m)
  have hb' : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hp : 0 < (b : ℝ) := by linarith
  have hα : 0 < root := by linarith [root_mem.1]
  have ha : 0 < (w.a : ℝ) := by exact_mod_cast w.ha
  have hc : 0 < coefficient := by linarith [coefficient_mem.1]
  have hz : 0 < z := div_pos (mul_pos (by linarith) hc) ha
  obtain ⟨hq, p, hroot, hfar⟩ := separated_logs hb hb9 w.ha w.hab
  have hpow : (2 : ℝ) ^ 1000 ≤ (b : ℝ) ^ w.l := by exact_mod_cast hbig
  have h64 : (64 : ℝ) ≤ 2 ^ 1000 := by exact_mod_cast (show 64 ≤ 2 ^ 1000 by decide +kernel)
  have he : G = ((b : ℝ) - 1) * coefficient * root ^ n / (w.a * (b : ℝ) ^ (w.l + w.m)) := by
    dsimp [G, z]
    ring
  have hg := w.leading_error hb hb9
  rw [← he, neg_sub, Real.exp_sub, Real.exp_log (by norm_num), ← Real.log_pow,
    Real.exp_log (pow_pos hp _)] at hg
  have hh : (32 : ℝ) ≤ 1 / 2 * 2 ^ 1000 := by
    calc
      32 = (1 / 2 : ℝ) * 64 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h64 (by norm_num)
  have hlog := close_log (by positivity : 0 ≤ 32 / (2 : ℝ) ^ 1000)
    ((div_le_iff₀ (by positivity)).mpr hh) (hg.trans (by gcongr))
  have hlogG : Real.log G = Real.log z + n * Real.log root - (w.l + w.m : ℝ) * Real.log b := by
    dsimp only [G]
    rw [Real.log_div (mul_pos hz (pow_pos hα _)).ne' (pow_pos hp _).ne',
      Real.log_mul hz.ne' (pow_pos hα _).ne', Real.log_pow, Real.log_pow, Nat.cast_add]
  have hqsmall : (q : ℝ) * (2 * (32 / (2 : ℝ) ^ 1000)) ≤ 1 / 10000 := by
    have hq' : (q : ℝ) ≤ 2 ^ 950 := by exact_mod_cast hq
    calc
      _ ≤ (2 : ℝ) ^ 950 * (2 * (32 / 2 ^ 1000)) := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show 2 ^ 950 * (2 * 32) * 10000 ≤ 1 * 2 ^ 1000 by decide +kernel)
  have hnsmall : (n : ℝ) * (2 / precision) ≤ 1 / 10000 := by
    have hn' : (n : ℝ) ≤ 2 ^ 900 := by exact_mod_cast hn.le
    calc
      _ ≤ (2 : ℝ) ^ 900 * (2 / precision) := by gcongr
      _ ≤ _ := by
        have hP : 0 < (precision : ℝ) := by exact_mod_cast (show 0 < precision by decide +kernel)
        rw [← mul_div_assoc, div_le_div_iff₀ hP (by norm_num)]
        exact_mod_cast (show 2 ^ 900 * 2 * 10000 ≤ 1 * precision by decide +kernel)
  let k : ℤ := q * (w.l + w.m : ℤ) - n * p
  have h := hfar k
  have eq : (q : ℝ) * Real.log z - k * Real.log b =
      q * Real.log G - n * (q * Real.log root - p * Real.log b) := by
    dsimp [k]
    push_cast
    rw [hlogG]
    ring
  change 1 / 2000 ≤ |(q : ℝ) * Real.log z - k * Real.log b| at h
  rw [eq] at h
  have ht := abs_sub (q * Real.log G) (n * (q * Real.log root - p * Real.log b))
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ (q : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)] at ht
  linarith only [h, ht, (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg q)).trans hqsmall,
    (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg n)).trans hnsmall]

private lemma Blocks.trailing_long {n b : ℕ} (w : Blocks n b) (hn : 10000 < n) (hb : 2 ≤ b)
    (hb9 : b ≤ 9) (hsmall : b ^ w.l < 2 ^ 1000) : 914 ≤ w.m := by
  have hb' : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hp : 0 < (b : ℝ) := by linarith
  have hα : 0 < root := by linarith [root_mem.1]
  have hlogα : 3 / 10 ≤ Real.log root := by
    have i := inv_anti₀ (by norm_num : 0 < (146 / 100 : ℝ)) root_mem.1
    norm_num at i
    linarith [Real.one_sub_inv_le_log_of_pos hα]
  have hlogb := Real.log_le_log hp (show (b : ℝ) ≤ 3 ^ 2 by norm_num; exact_mod_cast hb9)
  rw [Real.log_pow] at hlogb
  norm_num at hlogb
  have hL := Real.log_le_log (pow_pos hp w.l)
    (show (b : ℝ) ^ w.l ≤ 2 ^ 1000 by exact_mod_cast hsmall.le)
  rw [Real.log_pow, Real.log_pow] at hL
  norm_num at hL
  have h := (narayanaCowsSequence_concat_log_bounds root_cube hb (by omega) w.ha w.hab w.hdb
    w.hl w.hm w.distinct w.eqn).2
  push_cast at h
  by_contra! hlt
  have hm : (w.m : ℝ) ≤ 914 := by exact_mod_cast hlt.le
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn.le
  linarith only [h, hL, mul_le_mul hn' hlogα (by norm_num) (Nat.cast_nonneg n),
    mul_le_mul hm (show Real.log b ≤ 2.2 by linarith only [hlogb, Real.log_three_lt_d9])
      (Real.log_nonneg (by linarith only [hb'])) (by norm_num), Real.log_two_lt_d9]

private def parameters : ℕ → ℕ × ℕ × ℕ
  | 3 | 9 => (3, 8, 580)
  | 5 => (5, 31, 400)
  | 7 => (7, 57, 330)
  | _ => (2, 7, 912)

private lemma parameters_valid {b : ℕ} (hb : 2 ≤ b) (hb9 : b ≤ 9) :
    0 < (parameters b).1 ∧ 0 < (parameters b).2.1 ∧
      (parameters b).1 ∣ b ∧ (parameters b).2.2 ≤ 914 := by
  interval_cases b <;> decide

section

set_option Elab.async false

set_option maxRecDepth 8192 in
private lemma suffix_3 : suffixCheck 3 3 8 580 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_4 : suffixCheck 4 2 7 912 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_5 : suffixCheck 5 5 31 400 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_6 : suffixCheck 6 2 7 912 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_7 : suffixCheck 7 7 57 330 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_8 : suffixCheck 8 2 7 912 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma suffix_9 : suffixCheck 9 3 8 580 = true := by decide +kernel

end

private lemma suffix_checks {b : ℕ} (hb : 2 ≤ b) (hb9 : b ≤ 9) :
    suffixCheck b (parameters b).1 (parameters b).2.1 (parameters b).2.2 = true := by
  interval_cases b
  · exact binary_suffix_check
  · exact suffix_3
  · exact suffix_4
  · exact suffix_5
  · exact suffix_6
  · exact suffix_7
  · exact suffix_8
  · exact suffix_9

private lemma Blocks.trailing_exclusion {n b : ℕ} (w : Blocks n b) (hb : 2 ≤ b) (hb9 : b ≤ 9)
    (hn : n < 2 ^ 900) (hm : 914 ≤ w.m) : n ≤ 10000 := by
  let p := (parameters b).1
  let t := (parameters b).2.1
  let k := (parameters b).2.2
  have hpars : 0 < p ∧ 0 < t ∧ p ∣ b ∧ k ≤ 914 := parameters_valid hb hb9
  have hdiv := (pow_dvd_pow p (hpars.2.2.2.trans hm)).trans (pow_dvd_pow_of_dvd hpars.2.2.1 w.m)
  have he : (b - 1) * narayanaCowsSequence n + w.d = w.prefix * b ^ w.m := by
    have hr := w.eq_real hb
    have h : (((b - 1) * narayanaCowsSequence n + w.d : ℕ) : ℝ) = ↑(w.prefix * b ^ w.m : ℕ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
      exact hr
    exact_mod_cast h
  apply suffixCheck_sound (d := w.d) (t := t) hn hpars.1 hpars.2.1 w.hdb
    (by rw [he]; exact hdiv.trans (dvd_mul_left _ _))
  change suffixCheck b (parameters b).1 (parameters b).2.1 (parameters b).2.2 = true
  exact suffix_checks hb hb9

private def solutions : Finset (ℕ × ℕ) :=
  {(4, 2), (5, 3), (6, 2), (6, 4), (7, 2), (7, 3), (7, 4), (7, 6), (8, 3),
    (8, 4), (8, 5), (8, 6), (8, 7), (8, 9), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9),
    (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (11, 2), (11, 7), (11, 8), (11, 9),
    (12, 3), (12, 4), (12, 7), (12, 8), (12, 9), (13, 2), (13, 4), (13, 5), (13, 7),
    (13, 8), (14, 6), (17, 7), (17, 9), (18, 5)}

private def prefixDigits (b d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => d + b * prefixDigits b d k x

private lemma prefixDigits_value {b : ℕ} (hb : 2 ≤ b) (d k x : ℕ) :
    (b - 1) * prefixDigits b d k x = d * (b ^ k - 1) + b ^ k * ((b - 1) * x) := by
  induction k with
  | zero => simp [prefixDigits]
  | succ k ih =>
    rw [prefixDigits, Nat.mul_add, mul_left_comm (b - 1) b, ih]
    zify [Nat.one_le_pow k b (by omega), Nat.one_le_pow (k + 1) b (by omega),
      show 1 ≤ b by omega]
    ring

private def scan (b : ℕ) : ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _ => true
  | t + 1, x, d, changed =>
    if x = 0 then changed
    else if x % b = d then scan b t (x / b) d changed
    else !changed && scan b t (x / b) (x % b) true

private lemma scan_digit {b d x : ℕ} (hd : d < b) (hx : d + b * x ≠ 0)
    (t p : ℕ) (c : Bool) :
    scan b (t + 1) (d + b * x) p c =
      if d = p then scan b t x p c else !c && scan b t x d true := by
  rw [scan, ite_eq_right hx]
  simp [Nat.add_mul_div_left _ _ (by omega : 0 < b),
    Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd]

private lemma scan_repeated {b d x : ℕ} (hd : d < b) (hx : 0 < x ∨ 0 < d)
    {c : Bool} (h : ∀ t, scan b t x d c = true) :
    ∀ k t, scan b t (prefixDigits b d k x) d c = true := by
  have hb : 0 < b := by omega
  have hpos (k : ℕ) : 0 < prefixDigits b d (k + 1) x := by
    induction k with
    | zero => rcases hx with hx | hd' <;> simp only [prefixDigits] <;> positivity
    | succ k ih => simp only [prefixDigits] at ih ⊢; positivity
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    rintro (_ | t)
    · rfl
    · rw [prefixDigits, scan_digit hd (hpos k).ne', ite_eq_left rfl]
      exact ih t

private lemma scan_concat {b x : ℕ} (hb : 2 ≤ b) (h : IsConcatTwoRepdigitsBase b x) (t : ℕ) :
    scan b t x (x % b) false = true := by
  obtain ⟨a, d, l, m, ha, hab, hdb, hl, hm, had, he⟩ := h
  have hx : x = prefixDigits b d m (prefixDigits b a l 0) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b - 1)
    rw [he, prefixDigits_value hb, prefixDigits_value hb, mul_zero, mul_zero, add_zero]
    ac_rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hpos : 0 < prefixDigits b a (j + 1) 0 := by unfold prefixDigits; omega
  have hlow : x % b = d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [hx, prefixDigits, Nat.mod_eq_of_lt hdb]
  rw [hlow, hx]
  apply scan_repeated hdb (Or.inl hpos)
  rintro (_ | u)
  · rfl
  · rw [prefixDigits, scan_digit hab hpos.ne', ite_eq_right had]
    simpa only [Bool.not_false, Bool.true_and] using
      scan_repeated hab (x := 0) (Or.inr ha) (c := true)
        (fun u => by cases u <;> rfl) j u

private def checkTerms : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | count + 1, k, x, y, z =>
    ((List.range 8).all fun j =>
      !scan (j + 2) 40 x (x % (j + 2)) false || decide ((k, j + 2) ∈ solutions)) &&
      checkTerms count (k + 1) y z (z + x)

private lemma checkTerms_sound (count k : ℕ)
    (h : checkTerms count k (narayanaCowsSequence k) (narayanaCowsSequence (k + 1))
      (narayanaCowsSequence (k + 2)) = true) {n b : ℕ} (hk : k ≤ n) (hn : n < k + count)
    (hb : 2 ≤ b) (hb' : b ≤ 9) (hc : IsConcatTwoRepdigitsBase b (narayanaCowsSequence n)) :
    (n, b) ∈ solutions := by
  induction count generalizing k with
  | zero => omega
  | succ count ih =>
    rw [checkTerms, Bool.and_eq_true] at h
    rcases hk.eq_or_lt with rfl | hlt
    · have hj := List.all_eq_true.mp h.1 (b - 2) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hb, scan_concat hb hc] at hj
      simpa using hj
    · exact ih (k + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 65536 in
private theorem search_result : checkTerms 10001 0 0 1 1 = true := by decide +kernel

private lemma listed_concat {n b : ℕ} (h : (n, b) ∈ solutions) :
    IsConcatTwoRepdigitsBase b (narayanaCowsSequence n) := by
  let valid (p : ℕ × ℕ) :=
    let x := narayanaCowsSequence p.1
    let ds := p.2.digits x
    let a := ds.getLastD 0
    let d := x % p.2
    let m := (ds.takeWhile (· == d)).length
    let l := ds.length - m
    1 ≤ a ∧ a < p.2 ∧ d < p.2 ∧ 1 ≤ l ∧ 1 ≤ m ∧ a ≠ d ∧
      (p.2 - 1) * x = a * (p.2 ^ l - 1) * p.2 ^ m + d * (p.2 ^ m - 1)
  have checks : ∀ p ∈ solutions, valid p := by decide +kernel
  exact ⟨_, _, _, _, checks (n, b) h⟩

private theorem classification_through_10000 {n b : ℕ} (hn : n ≤ 10000) (hb : 2 ≤ b)
    (hb' : b ≤ 9) : IsConcatTwoRepdigitsBase b (narayanaCowsSequence n) ↔ (n, b) ∈ solutions :=
  ⟨checkTerms_sound 10001 0 search_result (Nat.zero_le _) (by omega) hb hb', listed_concat⟩

/-- **Narayana numbers that concatenate two repdigits in bases 2 to 9.** Let $(N_n)$ be
Narayana's cows sequence and let $2 \le b \le 9$. Then $N_n$ is a concatenation of two repdigits
in base $b$ if and only if $(n, b)$ is one of the following $43$ pairs: $n = 4$ and $b = 2$;
$n = 5$ and $b = 3$; $n = 6$ and $b \in \{2, 4\}$; $n = 7$ and $b \in \{2, 3, 4, 6\}$; $n = 8$
and $b \in \{3, 4, 5, 6, 7, 9\}$; $n = 9$ and $b \in \{4, 5, 6, 7, 8, 9\}$; $n = 10$ and
$b \in \{5, 6, 7, 8, 9\}$; $n = 11$ and $b \in \{2, 7, 8, 9\}$; $n = 12$ and
$b \in \{3, 4, 7, 8, 9\}$; $n = 13$ and $b \in \{2, 4, 5, 7, 8\}$; $n = 14$ and $b = 6$;
$n = 17$ and $b \in \{7, 9\}$; $n = 18$ and $b = 5$.

The corresponding values and expansions are $N_4 = 2 = (10)_2$, $N_5 = 3 = (10)_3$,
$N_6 = 4 = (100)_2 = (10)_4$, $N_7 = 6 = (110)_2 = (20)_3 = (12)_4 = (10)_6$,
$N_8 = 9 = (100)_3 = (21)_4 = (14)_5 = (13)_6 = (12)_7 = (10)_9$,
$N_9 = 13 = (31)_4 = (23)_5 = (21)_6 = (16)_7 = (15)_8 = (14)_9$,
$N_{10} = 19 = (34)_5 = (31)_6 = (25)_7 = (23)_8 = (21)_9$,
$N_{11} = 28 = (11100)_2 = (40)_7 = (34)_8 = (31)_9$,
$N_{12} = 41 = (1112)_3 = (221)_4 = (56)_7 = (51)_8 = (45)_9$,
$N_{13} = 60 = (111100)_2 = (330)_4 = (220)_5 = (114)_7 = (74)_8$, $N_{14} = 88 = (224)_6$,
$N_{17} = 277 = (544)_7 = (337)_9$ and $N_{18} = 406 = (3111)_5$.

Source: Prasanta Kumar Ray and Kisan Bhoi, *Narayana Numbers Which Are Concatenations of Two
Base b Repdigits*, INTEGERS 24 (2024), Article A20, Theorem 1 (`integers-2024-A20-thm-1`). -/
public theorem narayanaCowsSequence_isConcatTwoRepdigitsBase_iff {n b : ℕ} (hb : 2 ≤ b)
    (hb9 : b ≤ 9) :
    IsConcatTwoRepdigitsBase b (narayanaCowsSequence n) ↔
      (n, b) ∈ ({(4, 2), (5, 3), (6, 2), (6, 4), (7, 2), (7, 3), (7, 4), (7, 6), (8, 3),
        (8, 4), (8, 5), (8, 6), (8, 7), (8, 9), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9),
        (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (11, 2), (11, 7), (11, 8), (11, 9),
        (12, 3), (12, 4), (12, 7), (12, 8), (12, 9), (13, 2), (13, 4), (13, 5), (13, 7),
        (13, 8), (14, 6), (17, 7), (17, 9), (18, 5)} : Finset (ℕ × ℕ)) := by
  change IsConcatTwoRepdigitsBase b (narayanaCowsSequence n) ↔ (n, b) ∈ solutions
  by_cases hn : n ≤ 10000
  · exact classification_through_10000 hn hb hb9
  refine ⟨?_, listed_concat⟩
  rintro ⟨a, d, l, m, ha, hab, hdb, hl, hm, had, heq⟩
  let w : Blocks n b := ⟨a, d, l, m, ha, hab, hdb, hl, hm, had, heq⟩
  have hn' : 10000 < n := Nat.lt_of_not_ge hn
  have hi := w.index_lt hn' hb hb9
  have trailing := w.trailing_long hn' hb hb9 (w.leading_small hb hb9 hi)
  exact (hn (w.trailing_exclusion hb hb9 hi trailing)).elim

end MetaMathlibExt
