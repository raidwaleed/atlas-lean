/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductPDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.QBinomialTheorem
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd coefficients of the sixth-order mock theta function σ

`MetaMathlibExt.mockThetaSigma_odd_eq_sum_regular` expresses each odd coefficient of σ
as a sum of coefficients of the squared Euler quotient at shifts equal to three times the triangular numbers.
-/

open PowerSeries Finset MathlibExt Filter
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

noncomputable section

local notation "𝔣" => qEulerProduct
private abbrev S := ℤ⟦X⟧
private abbrev q : S := X

private def tri (n : ℕ) := (n + 1).choose 2

private lemma tri_step (i : ℕ) : tri (i + 1) = tri i + (i + 1) := by
  simpa only [tri, Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ' (i + 1) 1

private lemma tri_formula (i : ℕ) : tri i = i * (i + 1) / 2 := by
  simp [tri, Nat.choose_two_right, Nat.mul_comm]

private lemma le_tri (i : ℕ) : i ≤ tri i := by
  induction i with
  | zero => decide
  | succ i ih => rw [tri_step]; omega

-- Sum a family after shifting its kth member up by k degrees.
private def shiftedSum (f : ℕ → S) : S := ∑' k, q ^ k * f k

private lemma summable_shift (f : ℕ → S) : Summable fun k => q ^ k * f k := by
  apply (WithPiTopology.summable_iff_summable_coeff ℤ).mpr
  intro d
  apply summable_of_hasFiniteSupport
  apply (range (d + 1)).finite_toSet.subset
  intro k hk
  by_contra h
  have hdk : ¬ k ≤ d := by simpa using h
  exact hk (by simp [q, coeff_X_pow_mul', hdk])

private lemma coeff_shiftedSum (f : ℕ → S) (d : ℕ) :
    coeff d (shiftedSum f) = ∑ k ∈ range (d + 1), coeff d (q ^ k * f k) := by
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp (summable_shift f).hasSum d
  rw [shiftedSum, ← h.tsum_eq]
  apply tsum_eq_sum
  intro k hk
  have hdk : ¬ k ≤ d := by simpa using hk
  simp [q, coeff_X_pow_mul', hdk]

private lemma shiftedSum_mul (f : ℕ → S) (a : S) :
    shiftedSum (fun k => a * f k) = a * shiftedSum f := by
  unfold shiftedSum
  simpa only [mul_left_comm] using (summable_shift f).tsum_mul_left a

private lemma shiftedSum_sub (f g : ℕ → S) :
    shiftedSum (fun k => f k - g k) = shiftedSum f - shiftedSum g := by
  unfold shiftedSum
  simp only [mul_sub, (summable_shift f).tsum_sub (summable_shift g)]

private lemma shiftedSum_head (f : ℕ → S) :
    shiftedSum f = f 0 + q * shiftedSum (fun k => f (k + 1)) := by
  rw [shiftedSum, (summable_shift f).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ' q, mul_assoc]
  rw [(summable_shift (fun k => f (k + 1))).tsum_mul_left]
  rfl

private lemma coeff_shiftedSum' (f : ℕ → S) (d : ℕ) :
    coeff d (shiftedSum f) = ∑ i ∈ range (d + 1), coeff (d - i) (f i) := by
  rw [coeff_shiftedSum]
  apply sum_congr rfl
  intro i hi
  simp [q, coeff_X_pow_mul', Nat.le_of_lt_succ (mem_range.mp hi)]

private lemma shiftedSum_diag (f : ℕ → ℕ → S) :
    shiftedSum (fun n => ∑ ij ∈ antidiagonal n, f ij.1 ij.2) =
      shiftedSum (fun i => shiftedSum (f i)) := by
  ext d
  simp only [coeff_shiftedSum', map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  convert sum_range_diag_flip (d + 1) (fun i j => coeff (d - (i + j)) (f i j)) using 1
  · apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro i hi
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  · apply sum_congr rfl
    intro i hi
    rw [show d + 1 - i = d - i + 1 by have := mem_range.mp hi; omega]
    simp only [Nat.sub_sub]

private lemma shiftedSum_swap (f : ℕ → ℕ → S) :
    shiftedSum (fun i => shiftedSum (f i)) = shiftedSum (fun j => shiftedSum (fun i => f i j)) := by
  rw [← shiftedSum_diag, ← shiftedSum_diag]
  congr 1
  funext n
  exact Finset.Nat.sum_antidiagonal_swap.symm

-- Finite q-Pochhammer products and their unit inverses.
private def P (x : S) (n : ℕ) := qPochFin x n
private def I (x : S) (n : ℕ) := invOfUnit (P x n) 1
private def plus (x : S) (n : ℕ) := ∏ i ∈ range n, (1 + x ^ (i + 1))

private lemma ccP {x : S} (hx : constantCoeff x = 0) (n : ℕ) :
    constantCoeff (P x n) = 1 := by simp [P, qPochFin, hx]

private lemma PI {x : S} (hx : constantCoeff x = 0) (n : ℕ) : P x n * I x n = 1 :=
  mul_invOfUnit _ 1 (ccP hx n)

private lemma I0 (x : S) : I x 0 = 1 := by
  simpa [I, P] using mul_invOfUnit (1 : S) 1 (by simp)

private lemma Istep {x : S} (hx : constantCoeff x = 0) (n : ℕ) :
    (1 - x ^ (n + 1)) * I x (n + 1) = I x n := by
  have h := PI hx (n + 1)
  change qPochFin x (n + 1) * _ = 1 at h
  rw [qPochFin_succ] at h
  change P x n * _ * _ = 1 at h
  linear_combination I x n * h - ((1 - x ^ (n + 1)) * I x (n + 1)) * PI hx n

private def bin (x : S) (i j : ℕ) := gaussBinom x (i + j) i

private lemma bin_ratio {x : S} (hx : constantCoeff x = 0) (i j : ℕ) :
    bin x i j = P x (i + j) * I x i * I x j := by
  have h := gaussBinom_mul_qPochFin_mul_qPochFin x (i + j) i (by omega)
  simp only [Nat.add_sub_cancel_left] at h
  change bin x i j * P x i * P x j = P x (i + j) at h
  rw [← h]
  linear_combination - (bin x i j * (P x j * I x j)) * PI hx i - bin x i j * PI hx j

private lemma bin_symm {x : S} (hx : constantCoeff x = 0) (i j : ℕ) :
    bin x i j = bin x j i := by rw [bin_ratio hx, bin_ratio hx j, Nat.add_comm i]; ring

private lemma bin_step (x : S) (i j : ℕ) :
    bin x (i + 1) (j + 1) = bin x i (j + 1) + x ^ (i + 1) * bin x (i + 1) j := by
  simp only [bin, show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega,
    gaussBinom_succ_succ, show i + 1 + j = i + (j + 1) by omega]

private lemma plus_double (n : ℕ) : plus q n * P q n = P (q ^ 2) n := by
  simp only [plus, P, qPochFin, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  ring

private lemma split_inverse (n : ℕ) : plus q n * I (q ^ 2) n = I q n := by
  have h := PI (x := q ^ 2) (by simp [q]) n
  rw [← plus_double] at h
  linear_combination I q n * h - (plus q n * I (q ^ 2) n) * PI (x := q) (by simp [q]) n

private def lag (f : ℕ → S) : ℕ → S
  | 0 => 0
  | i + 1 => f i

private lemma shiftedSum_lag (f : ℕ → S) : shiftedSum (lag f) = q * shiftedSum f := by
  rw [shiftedSum_head]
  simp [lag]

private lemma shiftedSum_add (f g : ℕ → S) :
    shiftedSum (fun i => f i + g i) = shiftedSum f + shiftedSum g := by
  unfold shiftedSum
  simp only [mul_add, (summable_shift f).tsum_add (summable_shift g)]

private lemma bin_zero (x : S) (k : ℕ) : bin x k 0 = 1 := by simp [bin]

private lemma row_step (x : S) (k : ℕ) :
    bin x (k + 1) = fun i => bin x k i + x ^ (k + 1) * lag (bin x (k + 1)) i := by
  funext i
  cases i with
  | zero => simp [bin_zero, lag]
  | succ i => exact bin_step x k i

private lemma row_step' {x : S} (hx : constantCoeff x = 0) (k : ℕ) :
    bin x (k + 1) = fun i => x ^ i * bin x k i + lag (bin x (k + 1)) i := by
  funext i
  cases i with
  | zero => simp [bin_zero, lag]
  | succ i =>
    rw [bin_symm hx, bin_step, bin_symm hx i, bin_symm hx (i + 1)]
    simp [lag, add_comm]

private def odds (n : ℕ) : S := ∏ k ∈ range (n + 1), (1 - q ^ (2 * k + 1))

private lemma odds_row (n : ℕ) : odds n * shiftedSum (bin (q ^ 2) n) = 1 := by
  induction n with
  | zero =>
    have h := shiftedSum_head (fun _ => (1 : S))
    simp only [odds, prod_range_one, Nat.mul_zero, zero_add, pow_one,
      show bin (q ^ 2) 0 = fun _ => 1 by funext i; simp [bin]]
    linear_combination h
  | succ n ih =>
    have h := congrArg shiftedSum (row_step (q ^ 2) n)
    rw [shiftedSum_add, shiftedSum_mul, shiftedSum_lag] at h
    rw [show odds (n + 1) = odds n * (1 - q ^ (2 * (n + 1) + 1)) by
      simp [odds, prod_range_succ], pow_succ, pow_mul]
    linear_combination odds n * h + ih

private lemma odds_inverse (n : ℕ) : invOfUnit (odds n) 1 = shiftedSum (bin (q ^ 2) n) := by
  have hc : constantCoeff (odds n) = 1 := by simp [odds, q]
  linear_combination shiftedSum (bin (q ^ 2) n) * mul_invOfUnit (odds n) 1 hc -
    invOfUnit (odds n) 1 * odds_row n

-- The extra exponent changes the shift from i to the ith triangular number.
private def triSum (f : ℕ → S) : S := shiftedSum fun i => q ^ (i.choose 2) * f i

private lemma triSum_add (f g : ℕ → S) :
    triSum (fun i => f i + g i) = triSum f + triSum g := by
  simp only [triSum, mul_add, shiftedSum_add]

private lemma triSum_mul (a : S) (f : ℕ → S) :
    triSum (fun i => a * f i) = a * triSum f := by
  simp only [triSum, mul_left_comm (q ^ _ : S) a, shiftedSum_mul]

private lemma choose_step (i : ℕ) : (i + 1).choose 2 = i.choose 2 + i := by
  simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ' i 1

private lemma moment_lag (f : ℕ → S) :
    triSum (lag f) = q * triSum (fun i => q ^ i * f i) := by
  rw [triSum, shiftedSum_head]
  simp only [lag, mul_zero, zero_add, choose_step, pow_add, mul_assoc, triSum]

private def rowSum (k : ℕ) := triSum (bin q k)
private def lagSum (k : ℕ) := triSum (lag (bin q k))

-- The two Pascal recurrences eliminate the shifted row and relate rows two apart.
private lemma rowSum_step (k : ℕ) : (1 - q ^ (k + 2)) * rowSum (k + 2) = rowSum k := by
  have h (a : ℕ) : rowSum (a + 1) = rowSum a + q ^ (a + 1) * lagSum (a + 1) := by
    simpa only [rowSum, lagSum, triSum_add, triSum_mul] using congrArg triSum (row_step q a)
  have h' := congrArg triSum (row_step' (x := q) (by simp [q]) (k + 1))
  rw [triSum_add] at h'
  have he : q * rowSum (k + 2) = lagSum (k + 1) + q * lagSum (k + 2) := by
    simpa only [rowSum, lagSum, moment_lag, mul_add] using congrArg (q * ·) h'
  have h₁ := h k
  have h₂ := h (k + 1)
  change rowSum (k + 2) = rowSum (k + 1) + q ^ (k + 2) * lagSum (k + 2) at h₂
  rw [pow_succ q (k + 1)] at h₂ ⊢
  linear_combination h₁ + h₂ - q ^ (k + 1) * he

private lemma rowSum_even (k : ℕ) : rowSum (2 * k) = rowSum 0 * I (q ^ 2) k := by
  induction k with
  | zero => simp [I0]
  | succ k ih =>
    have h := rowSum_step (2 * k)
    rw [ih] at h
    have e := Istep (x := q ^ 2) (by simp [q]) k
    rw [← pow_mul, Nat.mul_succ] at e
    rw [Nat.mul_succ]
    apply mul_left_cancel₀ (a := 1 - q ^ (2 * k + 2))
    · intro hz
      have := congrArg constantCoeff hz
      simp [q] at this
    linear_combination h - rowSum 0 * e

private lemma rowSum_zero : rowSum 0 = triangularThetaSeries := by
  ext d
  rw [rowSum, triSum, coeff_shiftedSum, triangularThetaSeries, coeff_mk]
  simp only [bin, gaussBinom_zero_right, mul_one, ← pow_add, q, coeff_X_pow]
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  rw [← tri_formula, tri, choose_step, Nat.add_comm]
  split_ifs <;> omega

private lemma twice_choose (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [choose_step]; nlinarith

-- Euler's two factors in an auxiliary power-series variable.
private def eulerAux (x a : S) : S⟦X⟧ :=
  mk fun n => x ^ (n.choose 2) * a ^ n * I x n

private def factor (a : S) : S⟦X⟧ := 1 + C a * X

private lemma aux_eq {x : S} (hx : constantCoeff x = 0) (a : S) :
    eulerAux x a = factor a * rescale x (eulerAux x a) := by
  ext1 n
  cases n with
  | zero =>
    have h : constantCoeff (rescale x (eulerAux x a)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_rescale, eulerAux, coeff_mk]
      simp [I0]
    simpa [eulerAux, factor, I0] using h.symm
  | succ n =>
    simp only [factor, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul,
      coeff_rescale, eulerAux, coeff_mk, choose_step, pow_add, pow_succ a]
    linear_combination (x ^ (n.choose 2) * x ^ n * a ^ n * a) * Istep hx n

private lemma aux_unique {A B F : S⟦X⟧} (hF : constantCoeff F = 1)
    (h₀ : coeff 0 A = coeff 0 B) (hA : A = F * rescale (q ^ 2) A)
    (hB : B = F * rescale (q ^ 2) B) : A = B := by
  suffices A - B = 0 by exact sub_eq_zero.mp this
  let D := A - B
  have hd : D = F * rescale (q ^ 2) D := by
    dsimp [D]
    rw [map_sub, mul_sub, ← hA, ← hB]
  change D = 0
  ext1 n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp only [D, map_sub, h₀, sub_self]
    have e := congrArg (coeff n) hd
    rw [coeff_mul, sum_eq_single (0, n)] at e
    · simp only [← coeff_zero_eq_constantCoeff] at hF
      simp only [hF, one_mul, coeff_rescale] at e
      have hn : (1 : S) - (q ^ 2) ^ n ≠ 0 := by
        intro hf
        simpa [q, h] using congrArg constantCoeff hf
      have hz : (1 - (q ^ 2) ^ n) * coeff n D = 0 := by linear_combination e
      exact (mul_eq_zero.mp hz).resolve_left hn
    · intro ij hij hne
      have ha := mem_antidiagonal.mp hij
      have hj : ij.2 < n := by
        by_contra! hb
        exact hne (Prod.ext (by omega) (by omega))
      simp [coeff_rescale, ih ij.2 hj]
    · simp

private lemma split_aux : eulerAux q q = eulerAux (q ^ 2) q * eulerAux (q ^ 2) (q ^ 2) := by
  apply aux_unique (F := factor q * factor (q ^ 2))
  · simp [factor]
  · simp [eulerAux, I0]
  · have h := aux_eq (x := q) (by simp [q]) q
    have h' := congrArg (rescale q) h
    simp only [map_mul, rescale_rescale, ← pow_two] at h'
    rw [h'] at h
    have ha : rescale q (factor q) = factor (q ^ 2) := by
      have hc : rescale q (C q) = C q := by
        ext1 n
        cases n <;> simp [coeff_rescale, coeff_C]
      simp [factor, rescale_X, pow_two, hc, mul_assoc]
    rw [ha, ← mul_assoc] at h
    exact h
  · conv_lhs =>
      rw [aux_eq (x := q ^ 2) (by simp [q]) q, aux_eq (x := q ^ 2) (by simp [q]) (q ^ 2)]
    rw [map_mul]
    ring

private lemma plus_expand {x : S} (hx : constantCoeff x = 0) (n : ℕ) (a : S) :
    (∏ i ∈ range n, (1 + a * x ^ i)) * I x n =
      ∑ ij ∈ antidiagonal n, a ^ ij.1 * x ^ (ij.1.choose 2) * I x ij.1 * I x ij.2 := by
  rw [prod_one_add_mul_pow_eq_sum_gaussBinom, sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  dsimp only
  have he : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  have hb := bin_ratio hx k (n - k)
  simp only [bin, he] at hb
  rw [hb]
  linear_combination (a ^ k * x ^ (k.choose 2) * I x k * I x (n - k)) * PI hx n

private lemma aux_product {x : S} (hx : constantCoeff x = 0) :
    eulerAux x x * mk (I x) = mk (fun n => plus x n * I x n) := by
  ext1 n
  rw [coeff_mul, coeff_mk, plus, show (∏ i ∈ range n, (1 + x ^ (i + 1))) =
    ∏ i ∈ range n, (1 + x * x ^ i) by simp [pow_succ']]
  rw [plus_expand hx]
  apply sum_congr rfl
  intro ij _
  simp only [eulerAux, coeff_mk]
  ring

-- Equate coefficients of the two auxiliary products after splitting off the even factors.
private lemma diagonal_identity (n : ℕ) :
    (∑ ij ∈ antidiagonal n, q ^ (tri ij.1) * plus q ij.1 * bin (q ^ 2) ij.1 ij.2) =
      ∑ ij ∈ antidiagonal n, q ^ (ij.1 ^ 2) * plus (q ^ 2) ij.2 * bin (q ^ 2) ij.1 ij.2 := by
  have e := congrArg (coeff n) (show eulerAux q q * mk (I (q ^ 2)) =
      eulerAux (q ^ 2) q * mk (fun k => plus (q ^ 2) k * I (q ^ 2) k) by
    rw [split_aux, mul_assoc, aux_product (by simp [q])])
  simp only [coeff_mul, eulerAux, coeff_mk] at e
  have hm := congrArg (P (q ^ 2) n * ·) e
  simp only [mul_sum] at hm
  convert hm using 1
  · apply sum_congr rfl
    intro ij hij
    rw [bin_ratio (by simp [q]), mem_antidiagonal.mp hij, tri, choose_step, pow_add]
    linear_combination (P (q ^ 2) n * q ^ (ij.1.choose 2) * q ^ ij.1 * I (q ^ 2) ij.2) *
      split_inverse ij.1
  · apply sum_congr rfl
    intro ij hij
    have ht : 2 * ij.1.choose 2 + ij.1 = ij.1 ^ 2 := by
      exact twice_choose _
    rw [bin_ratio (by simp [q]), mem_antidiagonal.mp hij, ← ht, pow_add, pow_mul]
    ring

private def expanded (f : S) : S := expand 2 two_ne_zero f

private lemma expand_bin (i j : ℕ) : expanded (bin q i j) = bin (q ^ 2) i j := by
  suffices ∀ n k, expanded (gaussBinom q n k) = gaussBinom (q ^ 2) n k from this _ _
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [expanded]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [expanded]
    | succ k =>
      change expand 2 two_ne_zero _ = _
      simp only [gaussBinom_succ_succ, map_add, map_mul, map_pow, q, expand_X] at ih ⊢
      simp only [← ih, expanded]

private lemma expand_plus (k : ℕ) : expanded (plus q k) = plus (q ^ 2) k := by
  simp [expanded, plus, q, expand_X]

private lemma shiftedSum_congr {f g : ℕ → S} (h : ∀ i, f i = g i) : shiftedSum f = shiftedSum g :=
  congrArg shiftedSum (funext h)

private lemma expand_moment (k : ℕ) :
    expanded (rowSum k) = shiftedSum (fun i => q ^ (i ^ 2) * bin (q ^ 2) k i) := by
  have cont : Continuous (expand 2 two_ne_zero : S → S) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    by_cases hd : 2 ∣ d
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (d / 2)).tendsto f
    · simp [coeff_expand, hd]
  have h := (summable_shift (fun i => q ^ (i.choose 2) * bin q k i)).hasSum.map
    (expand 2 two_ne_zero) cont
  rw [expanded, rowSum, triSum, shiftedSum, ← h.tsum_eq, shiftedSum]
  apply tsum_congr
  intro i
  simp only [Function.comp_apply, map_mul, map_pow,
    show expand 2 two_ne_zero q = q ^ 2 from expand_X ..,
    show expand 2 two_ne_zero (bin q k i) = _ from expand_bin k i]
  change (q ^ 2) ^ i * ((q ^ 2) ^ (i.choose 2) * _) = _
  rw [← pow_mul, ← pow_mul]
  have hh : 2 * i + 2 * i.choose 2 = i + i ^ 2 := by
    nlinarith [twice_choose i]
  rw [← mul_assoc, ← pow_add, hh, pow_add, mul_assoc]

private lemma sigma_rows : mockThetaSigma =
    q * shiftedSum (fun i => q ^ (tri i) * plus q i * shiftedSum (bin (q ^ 2) i)) := by
  rw [← shiftedSum_mul]
  ext d
  rw [mockThetaSigma, coeff_mk, map_sum, coeff_shiftedSum]
  apply sum_congr rfl
  intro i _
  have he : (i + 1) * (i + 2) / 2 = i + (tri i + 1) := by
    rw [← tri_formula (i + 1), tri_step]
    omega
  rw [he, pow_add, pow_succ]
  change coeff d (_ * plus q i * invOfUnit (odds i) 1) = _
  rw [odds_inverse]
  congr 1
  ring

private lemma sigma_expanded : mockThetaSigma =
    q * shiftedSum (fun k => expanded (plus q k * rowSum k)) := by
  rw [sigma_rows]
  congr 1
  calc
    _ = shiftedSum (fun i => shiftedSum (fun j => q ^ (tri i) * plus q i * bin (q ^ 2) i j)) := by
      simp_rw [shiftedSum_mul]
    _ = shiftedSum (fun i => shiftedSum (fun j =>
        q ^ (i ^ 2) * plus (q ^ 2) j * bin (q ^ 2) i j)) := by
      rw [← shiftedSum_diag, ← shiftedSum_diag]
      exact shiftedSum_congr diagonal_identity
    _ = shiftedSum (fun j => shiftedSum (fun i =>
        q ^ (i ^ 2) * plus (q ^ 2) j * bin (q ^ 2) i j)) :=
      shiftedSum_swap _
    _ = _ := by
      apply shiftedSum_congr
      intro j
      change _ = expand 2 two_ne_zero _
      rw [map_mul]
      change _ = expanded (plus q j) * expanded (rowSum j)
      rw [expand_plus, expand_moment, ← shiftedSum_mul]
      apply shiftedSum_congr
      intro i
      rw [bin_symm (x := q ^ 2) (by simp [q]) j]
      ring

private lemma coeff_even_pack (f : ℕ → S) (n : ℕ) :
    coeff (2 * n) (shiftedSum (fun i => expanded (f i))) =
      coeff n (shiftedSum (fun i => f (2 * i))) := by
  simp only [coeff_shiftedSum']
  let s := (range (n + 1)).image (2 * ·)
  have hs : s ⊆ range (2 * n + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simp only [mem_range] at hj ⊢
    omega
  rw [← sum_subset hs, sum_image]
  · apply sum_congr rfl
    intro i _
    rw [← Nat.mul_sub, expanded, coeff_expand_mul]
  · intro a _ b _ h
    change 2 * a = 2 * b at h
    omega
  · intro i hi hni
    apply coeff_expand_of_not_dvd
    intro hd
    have hi' := mem_range.mp hi
    apply hni
    apply mem_image.mpr
    exact ⟨i / 2, mem_range.mpr (by omega), by omega⟩

-- The geometric q-binomial sum at q^(a+1) is the inverse of the Euler product tail.
private def tailSeries (a : ℕ) : S := shiftedSum fun k => q ^ (a * k) * I q k

private lemma tail_step (a : ℕ) : tailSeries (a + 1) = (1 - q ^ (a + 1)) * tailSeries a := by
  have h : tailSeries a - tailSeries (a + 1) = q ^ (a + 1) * tailSeries a := by
    unfold tailSeries
    rw [← shiftedSum_sub, pow_succ, mul_assoc, ← shiftedSum_lag, ← shiftedSum_mul]
    apply shiftedSum_congr
    intro k
    cases k with
    | zero => simp [lag]
    | succ k =>
      simp only [lag, Nat.add_mul, one_mul, pow_add, Nat.mul_succ]
      have h := Istep (x := q) (by simp [q]) k
      rw [pow_succ] at h
      linear_combination (q ^ (a * k) * q ^ a) * h
  linear_combination - h

private lemma tail_product (a : ℕ) : tailSeries a = P q a * tailSeries 0 := by
  induction a with
  | zero => simp [P]
  | succ a ih =>
    rw [tail_step, ih]
    simp only [P, qPochFin_succ]
    ring

private lemma tail_zero : tailSeries 0 = invOfUnit (𝔣 1) 1 := by
  have ht : Tendsto tailSeries atTop (nhds 1) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (d + 1)] with a ha
    rw [tailSeries, shiftedSum_head, Nat.mul_zero, pow_zero, one_mul, I0, map_add]
    suffices coeff d (q * shiftedSum (fun k => q ^ (a * (k + 1)) * I q (k + 1))) = 0 by simp [this]
    have h : (fun k => q ^ (a * (k + 1)) * I q (k + 1)) =
        fun k => q ^ a * (q ^ (a * k) * I q (k + 1)) := by
      funext k
      rw [Nat.mul_succ, pow_add]
      ring
    rw [h, shiftedSum_mul, ← mul_assoc, ← pow_succ' q a]
    simp [q, coeff_X_pow_mul', show ¬ a + 1 ≤ d by omega]
  have hp : Tendsto (P q) atTop (nhds (𝔣 1)) := by
    change Tendsto (fun n => ∏ i ∈ range n, (1 - q ^ (i + 1))) atTop _
    simpa [q] using (hasProd_qEulerProduct 1 one_ne_zero).tendsto_prod_nat
  have he := tendsto_nhds_unique ht
    ((hp.mul_const (tailSeries 0)).congr fun a => (tail_product a).symm)
  have hinv := mul_invOfUnit (𝔣 1) 1 (constantCoeff_qEulerProduct (by decide))
  linear_combination - (invOfUnit (𝔣 1) 1) * he - tailSeries 0 * hinv

private lemma tail_cancel (i : ℕ) : I q i * tailSeries i = tailSeries 0 := by
  rw [tail_product]
  linear_combination tailSeries 0 * PI (x := q) (by simp [q]) i

private lemma double_plus_expand (n : ℕ) :
    plus q (2 * n) * I (q ^ 2) n =
      ∑ ij ∈ antidiagonal n, (q ^ (n + 1)) ^ ij.1 * q ^ (ij.1.choose 2) * I q ij.1 * I q ij.2 := by
  rw [← plus_expand (by simp [q])]
  have hh : plus q (2 * n) = plus q n * ∏ i ∈ range n, (1 + q ^ (n + 1) * q ^ i) := by
    unfold plus
    rw [two_mul, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [← pow_add, show n + i + 1 = n + 1 + i by omega]
  rw [hh, ← split_inverse n]
  ring

private def shiftDiff (i : ℕ) := 3 * tri i - i

private lemma shiftDiff_add (i : ℕ) : i + shiftDiff i = 3 * tri i := by
  unfold shiftDiff
  have := le_tri i
  omega

private lemma offset (i : ℕ) : 3 * tri i = (3 * i ^ 2 + 3 * i) / 2 := by
  have := twice_choose i
  rw [tri, choose_step]
  omega

-- Expanding the last n factors and writing n = i + j isolates the triangular shift.
private lemma shiftedSum_double_plus :
    shiftedSum (fun n => plus q (2 * n) * I (q ^ 2) n) =
      shiftedSum (fun i => q ^ (shiftDiff i) * tailSeries 0) := by
  calc
    _ = shiftedSum (fun n => ∑ ij ∈ antidiagonal n,
        q ^ (shiftDiff ij.1) * I q ij.1 * (q ^ (ij.1 * ij.2) * I q ij.2)) := by
      apply shiftedSum_congr
      intro n
      rw [double_plus_expand]
      apply sum_congr rfl
      intro ij hij
      obtain ⟨i, j⟩ := ij
      have he : i + j = n := mem_antidiagonal.mp hij
      subst n
      dsimp
      have hd : (i + j + 1) * i + i.choose 2 = shiftDiff i + i * j := by
        have h := shiftDiff_add i
        rw [tri, choose_step] at h
        nlinarith [twice_choose i]
      rw [← pow_mul, ← pow_add, hd, pow_add]
      ring
    _ = _ := by
      rw [shiftedSum_diag (fun i j => q ^ (shiftDiff i) * I q i * (q ^ (i * j) * I q j))]
      apply shiftedSum_congr
      intro i
      rw [shiftedSum_mul]
      change q ^ (shiftDiff i) * I q i * tailSeries i = _
      rw [mul_assoc, tail_cancel]

private lemma regular_factor : rowSum 0 * tailSeries 0 =
    (𝔣 2 * invOfUnit (𝔣 1) 1) ^ 2 := by
  rw [rowSum_zero, tail_zero]
  have h := triangularThetaSeries_mul_pentagonal
  rw [← qEulerProduct_eq_expand 2 two_ne_zero, ← qEulerProduct_one] at h
  have e := mul_invOfUnit (𝔣 1) 1 (constantCoeff_qEulerProduct (by decide))
  linear_combination (invOfUnit (𝔣 1) 1) ^ 2 * h -
    (triangularThetaSeries * invOfUnit (𝔣 1) 1) * e

/-- **Sum formula for the odd-indexed coefficients of $\sigma(q)$.** Let $P_\sigma(n)$ be the
coefficient of $q^n$ in the sixth-order mock theta function $\sigma(q)$, for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, and let $b_2^2(k)$ be the coefficient of $q^k$ in the
integer power series $(f_2 / f_1)^2$. Then for every $n \ge 0$,
$P_\sigma(2n+1) = \sum_{m \ge 0,\ (3m^2+3m)/2 \le n} b_2^2\bigl(n - (3m^2+3m)/2\bigr)$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 7 (`integers-2025-A72-thm-7`). -/
public theorem mockThetaSigma_odd_eq_sum_regular (n : ℕ) :
    coeff (2 * n + 1) mockThetaSigma =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => (3 * m ^ 2 + 3 * m) / 2 ≤ n),
        coeff (n - (3 * m ^ 2 + 3 * m) / 2) ((𝔣 2 * invOfUnit (𝔣 1) 1) ^ 2)
    := by
  rw [sigma_expanded, coeff_succ_X_mul, coeff_even_pack]
  have he : shiftedSum (fun i => plus q (2 * i) * rowSum (2 * i)) =
      shiftedSum (fun i => q ^ (shiftDiff i) * (𝔣 2 * invOfUnit (𝔣 1) 1) ^ 2) := by
    calc
      _ = rowSum 0 * shiftedSum (fun i => plus q (2 * i) * I (q ^ 2) i) := by
        rw [← shiftedSum_mul]
        apply shiftedSum_congr
        intro i
        rw [rowSum_even]
        ring
      _ = _ := by
        rw [shiftedSum_double_plus, ← shiftedSum_mul]
        apply shiftedSum_congr
        intro i
        rw [← regular_factor]
        ring
  rw [he, coeff_shiftedSum, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, ← pow_add, shiftDiff_add, offset, coeff_X_pow_mul']

end

end MetaMathlibExt
