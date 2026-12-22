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

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Even coefficients of the sixth-order mock theta function λ

`MetaMathlibExt.mockThetaLambda_even_eq_sum_regular` expresses the even coefficients of λ
as an alternating sum of coefficients of the cube of the generating function for
2-regular partitions.

The proof works modulo `X ^ L`. Adding the series at `X` and `-X` isolates the even powers.
A finite Bailey pair and the q-Gauss summation then give a theta series with exponents
`3 * k ^ 2`. Taking `L = 2 * n + 1` recovers the desired coefficient.
-/

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

noncomputable section

variable {R : Type*} [CommRing R] {q a b : R} {L : ℕ}

-- Here `poch q a n` is (a;q)ₙ and `u q n` is the inverse of (q;q)ₙ.
-- When q^L vanishes, products stop changing after L factors.
private def poch (q a : R) (n : ℕ) := ∏ i ∈ range n, (1 - a * q ^ i)

private def u (q : R) (n : ℕ) := Ring.inverse (poch q q n)

private lemma step (q a : R) (n : ℕ) :
    poch q a (n + 1) = poch q a n * (1 - a * q ^ n) :=
  prod_range_succ _ _

private lemma joinP (q a : R) (n m : ℕ) :
    poch q a (n + m) = poch q a n * poch q (a * q ^ n) m := by
  simp only [poch, prod_range_add, pow_add, mul_assoc]

private lemma vanish (hq : q ^ L = 0) {n : ℕ} (hn : L ≤ n) : q ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, hq, zero_mul]

private lemma stable (hq : q ^ L = 0) (a : R) {n : ℕ} (hn : L ≤ n) :
    poch q a n = poch q a L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [joinP, hq, show ∀ k, poch q 0 k = 1 by simp [poch]]

private lemma sqNil (hq : q ^ L = 0) : (q ^ 2) ^ L = 0 := by
  rw [← pow_mul]
  exact vanish hq (by omega)

private lemma unitP (ha : a ^ L = 0) (q : R) (n : ℕ) : IsUnit (poch q a n) := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [step]
    exact ih.mul (IsNilpotent.isUnit_one_sub ⟨L, by rw [mul_pow, ha, zero_mul]⟩)

private lemma pu (hq : q ^ L = 0) (n : ℕ) : poch q q n * u q n = 1 :=
  Ring.mul_inverse_cancel _ (unitP hq q n)

private lemma us (hq : q ^ L = 0) (n : ℕ) :
    (1 - q ^ (n + 1)) * u q (n + 1) = u q n := by
  apply (unitP hq q n).mul_left_cancel
  rw [← mul_assoc, pow_succ', ← step, pu hq, pu hq]

private lemma tailP (hq : q ^ L = 0) (n : ℕ) :
    poch q q L * u q n = poch q (q * q ^ n) L := by
  conv => lhs; rw [← stable hq q (Nat.le_add_left L n), joinP]
  rw [mul_right_comm, pu hq, one_mul]

private lemma splitP (q a : R) (n : ℕ) :
    poch q a (2 * n) = poch (q ^ 2) a n * poch (q ^ 2) (a * q) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [Nat.mul_succ, step, step, ih, step, step, pow_succ, pow_mul]
    ring

private lemma pm (q a : R) (n : ℕ) :
    poch q a n * poch q (-a) n = poch (q ^ 2) (a ^ 2) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [step, step, step, ← ih, ← pow_mul, Nat.mul_comm 2, pow_mul]
    ring

private def series (L : ℕ) (q a z : R) :=
  ∑ n ∈ range L, z ^ n * poch q a n * u q n

private lemma shiftSeries (hq : q ^ L = 0) (a z : R) (hz : z ^ L = 0) :
    (1 - z) * series L q a z = (1 - a * z) * series L q a (z * q) := by
  let g := fun i => z ^ i * (1 - q ^ i) * poch q a i * u q i
  have hs : g 0 = 0 := by simp [g]
  have he : g L = 0 := by simp [g, hz]
  rw [← sub_eq_zero, series, series, mul_sum, mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ ((sum_range_sub' g L).trans (by rw [hs, he, sub_zero]))
  apply sum_congr rfl
  intro i _
  dsimp only [g]
  rw [step, mul_right_comm (z ^ (i + 1)), mul_assoc _ (1 - q ^ (i + 1)), us hq,
    pow_succ, mul_pow]
  ring

private lemma binomial (hq : q ^ L = 0) (a z : R) (hz : z ^ L = 0) :
    poch q z L * series L q a z = poch q (a * z) L := by
  have h (n : ℕ) : poch q z n * series L q a z =
      poch q (a * z) n * series L q a (z * q ^ n) := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [step, step, mul_right_comm, ih, mul_right_comm, mul_assoc,
        shiftSeries hq a _ (by rw [mul_pow, hz, zero_mul]),
        pow_succ, ← mul_assoc z, ← mul_assoc a z, ← mul_assoc]
  rw [h L, hq, mul_zero]
  by_cases hl : L = 0
  · subst L
    simp only [pow_zero] at hz
    exact (subsingleton_of_zero_eq_one hz.symm).elim _ _
  have hu : u q 0 = 1 := by simpa [poch] using pu hq 0
  rw [series, sum_eq_single 0]
  · simp [poch, hu]
  · intro i _ hi
    simp [zero_pow hi]
  · simp [Nat.pos_of_ne_zero hl]

private lemma euler (hq : q ^ L = 0) (z : R) (hz : z ^ L = 0) :
    poch q z L * (∑ n ∈ range L, z ^ n * u q n) = 1 := by
  have h (n : ℕ) : poch q 0 n = 1 := by simp [poch]
  simpa only [zero_mul, series, h, mul_one] using binomial hq 0 z hz

private lemma doubleSum (hq : q ^ L = 0) (f : ℕ → R) :
    ∑ i ∈ range L, q ^ i * f i =
      ∑ k ∈ range L, ((q ^ 2) ^ k * f (2 * k) + q * (q ^ 2) ^ k * f (2 * k + 1)) := by
  have h (n : ℕ) : ∑ i ∈ range (2 * n), q ^ i * f i =
      ∑ k ∈ range n, ((q ^ 2) ^ k * f (2 * k) + q * (q ^ 2) ^ k * f (2 * k + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, pow_succ' q (2 * n),
        pow_mul, add_assoc]
  rw [← h L, two_mul L, sum_range_add]
  simp [pow_add, hq]

private lemma negNil (hq : q ^ L = 0) : (-q) ^ L = 0 := by rw [neg_pow, hq, mul_zero]

private lemma mulNil (hq : q ^ L = 0) (x : R) : (q * x) ^ L = 0 := by rw [mul_pow, hq, zero_mul]

-- Clearing the factors (1 + q^j) in the denominator replaces their reciprocal
-- product by (q;q)ₙ / (q²;q²)ₙ.
private def lam (L : ℕ) (q : R) :=
  ∑ n ∈ range L, (-q) ^ n * poch (q ^ 2) q n * poch q q n * u (q ^ 2) n

private def transform (L : ℕ) (q x : R) :=
  poch (q ^ 2) x L * poch (q ^ 2) (x * q) L * series L (q ^ 2) q (-x)

private lemma transform_eq (hq : q ^ L = 0) (x : R) (hx : x ^ L = 0) :
    poch (q ^ 2) (-x) L * transform L q x =
      poch (q ^ 2) x L * poch (q ^ 2) (x * q) L * poch (q ^ 2) (-(x * q)) L := by
  rw [transform, mul_left_comm, binomial (sqNil hq) _ _ (negNil hx), mul_neg, mul_comm q x]

-- Expand the tail of (q;q)ₙ by Euler's formula and exchange the two finite sums.
-- For odd j the transformed factor is unchanged by q ↦ -q, so those terms cancel.
private lemma transformed (hq : q ^ L = 0) :
    lam L q = ∑ j ∈ range L, q ^ j * transform L q (q * q ^ j) := by
  have h (n : ℕ) : poch q q n =
      poch q q L * ∑ j ∈ range L, (q * q ^ n) ^ j * u q j := by
    conv => rhs; rw [← stable hq q (Nat.le_add_left L n), joinP, mul_assoc,
      euler hq _ (mulNil hq _), mul_one]
  have ht (j : ℕ) : transform L q (q * q ^ j) =
      poch q (q * q ^ j) L * series L (q ^ 2) q (-(q * q ^ j)) := by
    rw [transform, ← splitP, stable hq _ (by omega)]
  unfold lam
  conv => lhs; arg 2; ext n; rw [h n]
  simp_rw [mul_sum, sum_mul, ht, series, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n _
  rw [← tailP hq, ← neg_mul, mul_pow (-q), mul_pow q, ← pow_mul, ← pow_mul q j,
    Nat.mul_comm n j]
  ring

private lemma pairOdd (hq : q ^ L = 0) (x : R) (hx : x ^ L = 0) :
    transform L (-q) x = transform L q x := by
  apply (unitP (negNil hx) (q ^ 2) L).mul_left_cancel
  rw [transform_eq hq _ hx, ← neg_sq q, transform_eq (negNil hq) _ hx, mul_neg, neg_neg,
    mul_right_comm]

private lemma pairEven (hq : q ^ L = 0) (x : R) (hx : x ^ L = 0) :
    transform L q x = poch ((q ^ 2) ^ 2) ((x * q) ^ 2) L *
      series L (q ^ 2) (-1) (-x) := by
  apply (unitP (negNil hx) (q ^ 2) L).mul_left_cancel
  rw [transform_eq hq _ hx, mul_left_comm (poch _ (-x) _),
    binomial (sqNil hq) _ _ (negNil hx), neg_one_mul, neg_neg, mul_assoc, pm, mul_comm]

private lemma symmSeries (q : R) (x : R) (hx : x ^ L = 0) :
    series L q (-1) (-x) + series L q (-1) x =
      2 * ∑ i ∈ range L, (x ^ 2) ^ i * (poch q (-1) (2 * i) * u q (2 * i)) := by
  let f := fun n => poch q (-1) n * u q n
  have h (z : R) : series L q (-1) z = ∑ n ∈ range L, z ^ n * f n := by
    simp only [series, f, mul_assoc]
  rw [h, h, doubleSum (negNil hx), doubleSum hx, ← sum_add_distrib, mul_sum, neg_sq]
  apply sum_congr rfl
  intro i _
  dsimp only [f]
  ring

private lemma evenPart (hq : q ^ L = 0) :
    lam L q + lam L (-q) =
      2 * ∑ k ∈ range L, (q ^ 2) ^ k * (poch ((q ^ 2) ^ 2) ((q ^ 2) ^ 2) L *
        u ((q ^ 2) ^ 2) k) * ∑ i ∈ range L, ((q ^ 2) * ((q ^ 2) ^ 2) ^ k) ^ i *
          (poch (q ^ 2) (-1) (2 * i) * u (q ^ 2) (2 * i)) := by
  rw [transformed hq, transformed (negNil hq), doubleSum hq, doubleSum (negNil hq),
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [pow_succ' _ (2 * k), pow_mul _ 2 k, neg_sq, neg_mul, mul_neg, neg_neg]
  have h := mulNil hq ((q ^ 2) ^ k)
  have ho := mulNil (sqNil hq) ((q ^ 2) ^ k)
  rw [← mul_assoc q q, ← sq q, pairOdd hq _ ho, pairEven hq _ h,
    pairEven (negNil hq) _ (negNil h)]
  simp only [neg_sq, neg_mul_neg, neg_neg]
  rw [show (q * (q ^ 2) ^ k * q) ^ 2 = (q ^ 2) ^ 2 * ((q ^ 2) ^ 2) ^ k by
    rw [mul_right_comm, ← sq, mul_pow, ← pow_mul (q ^ 2) k, Nat.mul_comm k, pow_mul (q ^ 2)],
    ← tailP (sqNil (sqNil hq))]
  have hs := symmSeries (q ^ 2) _ h
  rw [mul_pow, ← pow_mul (q ^ 2) k, Nat.mul_comm k 2, pow_mul] at hs
  linear_combination (q ^ 2) ^ k * (poch ((q ^ 2) ^ 2) ((q ^ 2) ^ 2) L *
    u ((q ^ 2) ^ 2) k) * hs

private lemma distinct (hq : q ^ L = 0) :
    poch (q ^ 2) q L * poch q (-q) L = 1 := by
  apply (unitP (sqNil hq) (q ^ 2) L).mul_left_cancel
  have h := splitP q q L
  rw [stable hq _ (by omega), ← sq q, mul_comm] at h
  rw [← mul_assoc, ← h, pm, mul_one]

private lemma collapse (hq : q ^ L = 0) (i : ℕ) :
    (∑ k ∈ range L, (q * (q ^ 2) ^ i) ^ k * u (q ^ 2) k) * u q (2 * i) =
      poch q (-q) L * u (q ^ 2) i := by
  have he := euler (sqNil hq) _ (mulNil hq ((q ^ 2) ^ i))
  apply (unitP (mulNil hq ((q ^ 2) ^ i)) (q ^ 2) L).mul_left_cancel
  rw [← mul_assoc, he, one_mul]
  apply (unitP hq q (2 * i)).mul_left_cancel
  rw [pu hq, splitP, ← sq q]
  have ht := joinP (q ^ 2) q i L
  rw [stable (sqNil hq) _ (by omega)] at ht
  rw [show poch (q ^ 2) q i * poch (q ^ 2) (q ^ 2) i *
      (poch (q ^ 2) (q * (q ^ 2) ^ i) L * (poch q (-q) L * u (q ^ 2) i)) =
      poch (q ^ 2) q i * poch (q ^ 2) (q * (q ^ 2) ^ i) L * poch q (-q) L *
        (poch (q ^ 2) (q ^ 2) i * u (q ^ 2) i) by ring, ← ht, distinct hq,
    pu (sqNil hq), one_mul]

private def weight (q : R) (i : ℕ) := q ^ i * poch q (-1) (2 * i)

-- After the odd terms cancel, sum over k first to leave only the weight
-- `q ^ i * (-1;q)_{2i} / (q²;q²)_i`, with q replaced by q².
private lemma reduced (hq : q ^ L = 0) :
    lam L q + lam L (-q) =
      poch ((q ^ 2) ^ 2) ((q ^ 2) ^ 2) L * poch (q ^ 2) (-(q ^ 2)) L *
        (2 * ∑ i ∈ range L, weight (q ^ 2) i * u ((q ^ 2) ^ 2) i) := by
  rw [evenPart hq]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  generalize hQ : q ^ 2 = Q
  have hnil := sqNil hq
  rw [hQ] at hnil
  have hc := collapse hnil i
  calc
    _ = 2 * poch (Q ^ 2) (Q ^ 2) L * weight Q i *
        ((∑ k ∈ range L, (Q * (Q ^ 2) ^ i) ^ k * u (Q ^ 2) k) * u Q (2 * i)) := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [weight, mul_pow, mul_pow, ← pow_mul (Q ^ 2) i, Nat.mul_comm i k, pow_mul]
      ring
    _ = _ := by rw [hc]; ring

-- The finite Bailey pair. Extending the kernel by zero keeps both sums rectangular.
private def ker (p : R) (n r : ℕ) :=
  if r ≤ n then u p (n - r) * u p (n + r) else 0

private def d (p : R) (r : ℕ) := (-1) ^ r * p ^ (r * (3 * r - 1) / 2)

private lemma dstep (p : R) (r : ℕ) :
    d p (r + 1) = -d p r * p ^ (3 * r + 1) := by
  have h : (r + 1) * (3 * (r + 1) - 1) = r * (3 * r - 1) + 2 * (3 * r + 1) := by
    cases r with
    | zero => rfl
    | succ r =>
      rw [show 3 * (r.succ + 1) - 1 = 3 * r + 5 by omega,
        show 3 * r.succ - 1 = 3 * r + 2 by omega]
      ring
  rw [d, d, h, Nat.add_mul_div_left _ _ (by decide : 0 < 2), pow_add, pow_succ]
  ring

private lemma kerStep (hp : q ^ L = 0) (n r : ℕ) :
    ker q n r = (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * ker q (n + 1) r := by
  by_cases h : r ≤ n
  · simp only [ker, ite_eq_left h, ite_eq_left (by omega : r ≤ n + 1),
      show n + 1 - r = n - r + 1 by omega, show n + 1 + r = n + r + 1 by omega]
    rw [mul_mul_mul_comm, us hp, us hp]
  · simp [ker, h, Nat.sub_eq_zero_of_le (show n + 1 ≤ r by omega)]

-- The difference of consecutive rows of the weighted kernel, after scaling,
-- is a difference in r. Summing it leaves just the correction at r = 0.
private def flux (p : R) (n r : ℕ) :=
  d p r * p ^ (n - r) * (1 - p ^ (n + r)) * ker p n r

private lemma fluxStep (hp : q ^ L = 0) (n r : ℕ) :
    flux q n (r + 1) =
      -d q r * q ^ (n + 2 * r) * (1 - q ^ (n - r)) * ker q n r := by
  by_cases h : r + 1 ≤ n
  · have hn : n - r = n - (r + 1) + 1 := by omega
    rw [flux, dstep, mul_assoc (-d q r), ← pow_add,
      show 3 * r + 1 + (n - (r + 1)) = n + 2 * r by omega,
      show n + (r + 1) = n + r + 1 by omega]
    simp only [ker, ite_eq_left h, ite_eq_left (by omega : r ≤ n), hn,
      show n + (r + 1) = n + r + 1 by omega]
    rw [← us hp (n + r), ← us hp (n - (r + 1))]
    ac_rfl
  · simp [flux, ker, h, Nat.sub_eq_zero_of_le (show n ≤ r by omega)]

private lemma telescope (hp : q ^ L = 0) (n r : ℕ) :
    (1 + q ^ r) * d q r * ((1 - q ^ (n + 1)) * ker q (n + 1) r - ker q n r) =
      flux q (n + 1) r - flux q (n + 1) (r + 1) := by
  rw [kerStep hp n, fluxStep hp, flux]
  by_cases hr : r ≤ n + 1
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hr
    rw [hs, Nat.add_sub_cancel_left]
    simp only [pow_add, two_mul r]
    ring
  · simp [ker, hr]

private lemma pair (hp : q ^ L = 0) (n : ℕ) (hn : n < L) :
    (∑ r ∈ range L, (1 + q ^ r) * d q r * ker q n r) - ker q n 0 = u q n := by
  induction n with
  | zero =>
    rw [sum_eq_single 0]
    · have hu : u q 0 = 1 := by simpa [poch] using pu hp 0
      simp [ker, d, hu]
    · intro r _ hr
      simp [ker, hr]
    · simp [hn]
  | succ n ih =>
    apply (IsNilpotent.isUnit_one_sub (show IsNilpotent (q ^ (n + 1)) from
      ⟨L, by rw [pow_succ', mul_pow, hp, zero_mul]⟩)).mul_left_cancel
    rw [us hp, ← ih (by omega)]
    have h0 : flux q (n + 1) 0 =
        (1 - q ^ (n + 1)) * ker q (n + 1) 0 - ker q n 0 := by
      rw [kerStep hp n]
      simp [flux, d]
      ring
    have he : flux q (n + 1) L = 0 := by simp [flux, ker, Nat.not_le.mpr hn]
    rw [mul_sub]
    have h : (1 - q ^ (n + 1)) *
        (∑ r ∈ range L, (1 + q ^ r) * d q r * ker q (n + 1) r) -
        (∑ r ∈ range L, (1 + q ^ r) * d q r * ker q n r) = flux q (n + 1) 0 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine Eq.trans ?_ ((sum_range_sub' (flux q (n + 1)) L).trans (by rw [he, sub_zero]))
      apply sum_congr rfl
      intro r _
      rw [← telescope hp]
      ring
    rw [h0] at h
    linear_combination h

-- Two uses of the binomial identity give the q-Gauss sum with denominators cleared.
private lemma tailSeries (hq : q ^ L = 0) (a : R) (hb : b ^ L = 0) (n : ℕ) :
    poch q b L * series L q a (b * q ^ n) =
      poch q b n * poch q (a * b * q ^ n) L := by
  conv => lhs; rw [← stable hq b (Nat.le_add_left L n), joinP, mul_assoc,
    binomial hq a _ (mulNil hb _), ← mul_assoc]

private def gaussSum (L : ℕ) (q a b z : R) :=
  ∑ n ∈ range L, z ^ n * poch q a n * u q n *
    (poch q b n * poch q (a * z * b * q ^ n) L)

private lemma gauss (hq : q ^ L = 0) (a : R) (hb : b ^ L = 0) {z : R} (hz : z ^ L = 0) :
    poch q z L * gaussSum L q a b z = poch q (a * z) L * poch q (z * b) L := by
  have h (j : ℕ) : poch q z L * (poch q (a * z) j * series L q a (z * q ^ j)) =
      poch q z j * poch q (a * z) L := by
    rw [mul_left_comm, tailSeries hq a hz, mul_left_comm,
      ← joinP, stable hq _ (Nat.le_add_left L j)]
  calc
    _ = ∑ j ∈ range L, b ^ j * u q j * poch q b L *
        (poch q z L * (poch q (a * z) j * series L q a (z * q ^ j))) := by
      simp_rw [gaussSum, ← tailSeries hq (a * z) hb, series, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro n _
      rw [mul_pow, mul_pow, ← pow_mul q n, Nat.mul_comm n j, pow_mul]
      ring
    _ = poch q (a * z) L * (poch q b L * series L q z b) := by
      simp_rw [h, series, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [binomial hq z b hb]

-- Shift the first nonzero row of each column to zero. The resulting q-Gauss sum
-- has base q² and parameters -q^(2r), -q^(2r+1) and argument q.
private def column (L : ℕ) (q : R) (r : ℕ) :=
  ∑ n ∈ range L, weight q n * ker (q ^ 2) n r

private lemma columnShift (hq : q ^ L = 0) (r : ℕ) :
    column L q r = ∑ n ∈ range L, weight q (r + n) * ker (q ^ 2) (r + n) r := by
  let f (n : ℕ) := weight q n * ker (q ^ 2) n r
  have h : ∑ n ∈ range r, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    simp [f, ker, Nat.not_le.mpr (mem_range.mp hn)]
  have h' : ∑ n ∈ range r, f (L + n) = 0 := by
    simp [f, weight, pow_add, hq]
  have he := sum_range_add f L r
  rw [h', add_zero, Nat.add_comm L r, sum_range_add, h, zero_add] at he
  exact he.symm

private lemma columnGauss (hq : q ^ L = 0) (r : ℕ) :
    poch (q ^ 2) (q ^ 2) L * column L q r =
      weight q r * gaussSum L (q ^ 2) (-((q ^ 2) ^ r)) (-((q ^ 2) ^ r) * q) q := by
  rw [columnShift hq, gaussSum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro n _
  have hx : -((q ^ 2) ^ r) * q * (-((q ^ 2) ^ r) * q) * (q ^ 2) ^ n =
      q ^ 2 * (q ^ 2) ^ (r + n + r) := by
    simp only [pow_add]
    ring
  rw [hx, ← tailP (sqNil hq), ker, ite_eq_left (Nat.le_add_right r n), Nat.add_sub_cancel_left,
    weight, weight, pow_add, Nat.mul_add, joinP, pow_mul q 2 r, neg_one_mul,
    splitP q _ n]
  ring

private lemma finishPoch (hq : q ^ L = 0) (r : ℕ) :
    (1 + (q ^ 2) ^ r) * poch q (-1) (2 * r) *
      (poch (q ^ 2) (-((q ^ 2) ^ r) * q) L * poch (q ^ 2) (q * (-((q ^ 2) ^ r) * q)) L) =
        2 * poch q (-q) L := by
  rw [mul_comm q (-((q ^ 2) ^ r) * q), ← splitP,
    stable hq _ (show L ≤ 2 * L by omega), ← pow_mul, neg_mul,
    mul_comm (q ^ (2 * r)) q, ← pow_succ',
    show (1 + q ^ (2 * r)) * poch q (-1) (2 * r) = poch q (-1) (2 * r + 1) by
      rw [step, neg_one_mul, sub_neg_eq_add, mul_comm],
    ← neg_one_mul (q ^ (2 * r + 1)), ← joinP, stable hq _ (by omega)]
  have h := joinP q (-1) 1 L
  rw [stable hq _ (by omega), pow_one, neg_one_mul] at h
  simpa [poch, one_add_one_eq_two] using h

private lemma columnEval (hq : q ^ L = 0) (r : ℕ) :
    (1 + (q ^ 2) ^ r) * (poch (q ^ 2) (q ^ 2) L * column L q r) =
      2 * q ^ r * poch q (-q) L ^ 2 := by
  rw [columnGauss hq]
  apply (unitP hq (q ^ 2) L).mul_left_cancel
  have hb : (-((q ^ 2) ^ r) * q) ^ L = 0 := by rw [mul_pow, hq, mul_zero]
  rw [mul_left_comm, mul_left_comm (poch (q ^ 2) q L), gauss (sqNil hq) _ hb hq, weight]
  calc
    _ = q ^ r * (2 * poch q (-q) L) := by rw [← finishPoch hq r]; ring
    _ = 2 * q ^ r * poch q (-q) L * (poch (q ^ 2) q L * poch q (-q) L) := by
      rw [distinct hq]
      ring
    _ = _ := by ring

private lemma switchSum (hq : q ^ L = 0) :
    ∑ n ∈ range L, weight q n * u (q ^ 2) n =
      (∑ r ∈ range L, (1 + (q ^ 2) ^ r) * d (q ^ 2) r * column L q r) - column L q 0 := by
  unfold column
  simp_rw [mul_sum]
  rw [sum_comm (s := range L) (t := range L), ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [← pair (sqNil hq) n (mem_range.mp hn), mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  ring

private lemma pentSquare (q : R) (r : ℕ) :
    d (q ^ 2) r * q ^ r = (-1) ^ r * q ^ (3 * r ^ 2) := by
  induction r with
  | zero => simp [d]
  | succ r ih =>
    rw [dstep, pow_succ q r, ← pow_mul q, pow_succ (-1 : R),
      show 3 * (r + 1) ^ 2 = 3 * r ^ 2 + 2 * (3 * r + 1) + 1 by ring,
      pow_succ q (3 * r ^ 2 + 2 * (3 * r + 1)), pow_add q]
    linear_combination -q ^ (2 * (3 * r + 1)) * q * ih

private def theta (L : ℕ) (q : R) :=
  2 * (∑ r ∈ range L, (-1) ^ r * q ^ (3 * r ^ 2)) - 1

-- Keep the factor of two throughout, since it need not be cancellable in R.
private lemma evalWeighted (hq : q ^ L = 0) :
    poch (q ^ 2) (q ^ 2) L * (2 * ∑ n ∈ range L, weight q n * u (q ^ 2) n) =
      2 * poch q (-q) L ^ 2 * theta L q := by
  have h0 := columnEval hq 0
  rw [pow_zero, pow_zero, one_add_one_eq_two, mul_one] at h0
  have hs : poch (q ^ 2) (q ^ 2) L *
      (∑ r ∈ range L, (1 + (q ^ 2) ^ r) * d (q ^ 2) r * column L q r) =
      2 * poch q (-q) L ^ 2 * ∑ r ∈ range L, (-1) ^ r * q ^ (3 * r ^ 2) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← pentSquare]
    linear_combination d (q ^ 2) r * columnEval hq r
  rw [switchSum hq, mul_left_comm, mul_sub, hs, mul_sub, h0, theta]
  ring

private lemma evenIdentity (hq : q ^ L = 0) :
    lam L q + lam L (-q) =
      2 * (poch (q ^ 2) (-(q ^ 2)) L ^ 3 * theta L (q ^ 2)) := by
  rw [reduced hq, mul_comm (poch ((q ^ 2) ^ 2) _ _), mul_assoc, evalWeighted (sqNil hq)]
  ring

-- We only need the first L coefficients. The quotient by X^L makes the formal
-- variable nilpotent, so the preceding identities apply to the finite truncations.
private def proj (L : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ L})

private lemma projNil (L : ℕ) : (proj L X) ^ L = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private lemma coeffProj {f g : ℤ⟦X⟧} (h : proj L f = proj L g) {n : ℕ} (hn : n < L) :
    coeff n f = coeff n g := by
  have hd : X ^ L ∣ f - g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n hn

private def partialLam (L : ℕ) : ℤ⟦X⟧ :=
  ∑ n ∈ range L, (-1) ^ n * X ^ n * (∏ k ∈ range n, (1 - X ^ (2 * k + 1))) *
    invOfUnit (∏ k ∈ range n, (1 + X ^ (k + 1))) 1

private lemma mapPartial (π : ℤ⟦X⟧ →+* R) (hq : (π X) ^ L = 0) :
    π (partialLam L) = lam L (π X) := by
  have h (n : ℕ) :
      π (invOfUnit (∏ k ∈ range n, (1 + X ^ (k + 1))) 1) =
        poch (π X) (π X) n * u ((π X) ^ 2) n := by
    apply (unitP (negNil hq) (π X) n).mul_left_cancel
    rw [← mul_assoc (poch _ _ n), mul_comm (poch _ (-(π X)) n) (poch _ (π X) n),
      pm, pu (sqNil hq)]
    have hp : poch (π X) (-(π X)) n = π (∏ k ∈ range n, (1 + X ^ (k + 1))) := by
      simp only [poch, map_prod, map_add, map_mul, map_one, map_pow, pow_succ', neg_mul,
        sub_neg_eq_add]
    rw [hp, ← map_mul, mul_invOfUnit _ _ (by simp), map_one]
  rw [partialLam, map_sum, lam]
  apply sum_congr rfl
  intro n _
  rw [map_mul, h, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, neg_pow (π X)]
  have hp : π (∏ k ∈ range n, (1 - X ^ (2 * k + 1))) = poch ((π X) ^ 2) (π X) n := by
    simp only [poch, map_prod, map_sub, map_mul, map_pow, map_one, pow_succ' _ (2 * _), pow_mul]
  rw [hp, ← mul_assoc]

private lemma projEuler (L k : ℕ) (hk : k ≠ 0) :
    proj L (qEulerProduct k) = poch ((proj L X) ^ k) ((proj L X) ^ k) L := by
  let f (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 - X ^ (k * (i + 1)))
  have hp (n : ℕ) : proj L (f n) = poch ((proj L X) ^ k) ((proj L X) ^ k) n := by
    simp only [f, poch, map_prod, map_sub, map_one, map_mul, map_pow, pow_mul, pow_succ']
  rw [← hp L]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, sub_eq_zero]
  have ht := (hasProd_qEulerProduct k hk).tendsto_prod_nat
  rw [WithPiTopology.tendsto_iff_coeff_tendsto] at ht
  refine tendsto_nhds_unique (ht i) (tendsto_const_nhds.congr' ?_)
  refine Filter.eventually_atTop.mpr ⟨L, fun n hn => ?_⟩
  change coeff i (f L) = coeff i (f n)
  apply coeffProj (L := L) _ hi
  have hnil : ((proj L X) ^ k) ^ L = 0 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, projNil, zero_pow hk]
  rw [hp, hp, stable hnil _ hn]

local notation "𝔣" => qEulerProduct
local notation "E₂" => expand 2 (by decide : (2 : ℕ) ≠ 0)

private lemma projRegular (L : ℕ) :
    proj L (E₂ (𝔣 2 * invOfUnit (𝔣 1) 1)) =
      poch ((proj L X) ^ 2) (-((proj L X) ^ 2)) L := by
  have h1 : proj L (E₂ (𝔣 1)) = poch ((proj L X) ^ 2) ((proj L X) ^ 2) L := by
    rw [expand_qEulerProduct _ _ _ (by decide), Nat.mul_one, projEuler L 2 (by decide)]
  have h2 : proj L (E₂ (𝔣 2)) =
      poch (((proj L X) ^ 2) ^ 2) (((proj L X) ^ 2) ^ 2) L := by
    rw [expand_qEulerProduct _ _ _ (by decide), projEuler _ _ (by decide), pow_mul]
  apply (unitP (sqNil (projNil L)) ((proj L X) ^ 2) L).mul_left_cancel
  rw [pm, ← h1, ← h2, ← map_mul, ← map_mul, mul_left_comm,
    mul_invOfUnit _ _ (constantCoeff_qEulerProduct (by decide)), mul_one]

private lemma projIdentity (L : ℕ) :
    proj L (partialLam L + rescale (-1 : ℤ) (partialLam L)) =
      proj L (2 * E₂ ((𝔣 2 * invOfUnit (𝔣 1) 1) ^ 3 * theta L X)) := by
  have hr : proj L (rescale (-1 : ℤ) (partialLam L)) = lam L (-(proj L X)) := by
    have h := mapPartial ((proj L).comp (rescale (-1 : ℤ))) (L := L)
    rw [RingHom.comp_apply, rescale_neg_one_X, map_neg, RingHom.comp_apply] at h
    exact h (negNil (projNil L))
  have ht : proj L (E₂ (theta L X)) = theta L ((proj L X) ^ 2) := by
    simp only [theta, map_sub, map_mul, map_ofNat, map_sum, map_pow, map_one,
      map_neg, expand_X]
  rw [map_add, mapPartial _ (projNil L), hr, evenIdentity (projNil L), map_mul, map_ofNat,
    map_mul, map_pow, map_mul, map_pow, ht, projRegular]

private lemma evenCoeff (n : ℕ) :
    coeff (2 * n) mockThetaLambda =
      coeff n ((𝔣 2 * invOfUnit (𝔣 1) 1) ^ 3 * theta (2 * n + 1) X) := by
  have h := coeffProj (projIdentity (2 * n + 1)) (Nat.lt_succ_self (2 * n))
  rw [map_add, coeff_rescale, pow_mul, neg_sq, one_pow, one_pow, one_mul,
    two_mul (E₂ _), map_add, coeff_expand_mul] at h
  rw [mockThetaLambda, coeff_mk]
  change coeff (2 * n) (partialLam (2 * n + 1)) = _
  omega

private lemma squareIndices (n : ℕ) :
    (range (2 * n + 1)).filter (fun k => 3 * k ^ 2 ≤ n) =
      insert 0 ((Icc 1 n).filter (fun k => 3 * k ^ 2 ≤ n)) := by
  ext k
  simp only [mem_filter, mem_range, mem_insert, mem_Icc]
  by_cases hk : k = 0
  · simp [hk]
  have : k ≤ 3 * k ^ 2 := by nlinarith
  omega

private lemma coeffTheta (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (f * theta (2 * n + 1) X) =
      coeff n f + 2 * ∑ k ∈ (Icc 1 n).filter (fun k => 3 * k ^ 2 ≤ n),
        (-1) ^ k * coeff (n - 3 * k ^ 2) f := by
  have h (k : ℕ) : coeff n (f * ((-1) ^ k * X ^ (3 * k ^ 2))) =
      if 3 * k ^ 2 ≤ n then (-1) ^ k * coeff (n - 3 * k ^ 2) f else 0 := by
    rw [mul_left_comm, show (-1 : ℤ⟦X⟧) ^ k = C ((-1 : ℤ) ^ k) by simp,
      coeff_C_mul, coeff_mul_X_pow']
    split <;> simp
  rw [theta, mul_sub, mul_one, mul_left_comm, two_mul (f * _), map_sub, map_add,
    mul_sum, map_sum]
  simp_rw [h]
  rw [← sum_filter, squareIndices, sum_insert (by simp)]
  simp only [pow_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Nat.sub_zero, one_mul]
  ring

/-- **Even-index coefficients of the mock theta function $\lambda$.** Write
$\lambda(q) = \sum_{n \ge 0} P_\lambda(n) q^n$ for the sixth-order mock theta function $\lambda$,
let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and let $b_2^3(m)$ be the coefficient of $q^m$ in
$(f_2/f_1)^3$. Then for every $n \ge 0$,
$$
P_\lambda(2n) = b_2^3(n) + 2 \sum_{k \ge 1,\ 3k^2 \le n} (-1)^k b_2^3(n - 3k^2).
$$

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 8 (`integers-2025-A72-thm-8`). -/
public theorem mockThetaLambda_even_eq_sum_regular (n : ℕ) :
    coeff (2 * n) mockThetaLambda =
      coeff n ((𝔣 2 * invOfUnit (𝔣 1) 1) ^ 3) +
        2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 3 * k ^ 2 ≤ n),
          (-1) ^ k * coeff (n - 3 * k ^ 2) ((𝔣 2 * invOfUnit (𝔣 1) 1) ^ 3)
    := by
  rw [evenCoeff, coeffTheta]

end

end MetaMathlibExt
