/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import MathlibExt.Combinatorics.Enumerative.AnassasBelowDiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-polynomial and polynomial formulas for nonattacking bishops and anassas

This module completes the formalization of Eder G. Santos's results on nonattacking bishops and
anassas:

* `choose_mul_choose_eq_sum_santosBeta` (Lemma 9): expansion of $\binom{2x + z - q}{p}\binom{x}{q}$
  in the basis $\binom{2x + z}{i}$ with coefficients $\beta_i(p, q, z)$.
* `bishopsWhite_eq_quasi`, `bishopsBlack_eq_quasi`, and `bishopsSquare_eq_quasi` (Theorem 10):
  quasi-polynomial formulas for nonattacking bishops on white squares, black squares, and the full
  square board.
* `sum_anassasBelow_eq` (Theorem 13): closed-form Stirling sum for the total number of nonattacking
  anassas on the square board.
* `sum_anassasBelow_eq_poly` (Theorem 16): explicit polynomial formula for the total number of
  nonattacking anassas on the square board.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9, Theorem 10, Theorem 13, and
  Theorem 16.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-! ## Shared binomial and Stirling helpers -/

private theorem ring_choose_add {R : Type*} [CommRing R] [BinomialRing R]
    (r s : R) (k : ℕ) :
    Ring.choose (r + s) k = ∑ i ∈ range (k + 1), Ring.choose r i * Ring.choose s (k - i) := by
  rw [Ring.add_choose_eq k (Commute.all r s),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose r i * Ring.choose s j)]

private theorem ring_choose_add_symm {R : Type*} [CommRing R] [BinomialRing R]
    (r s : R) (k : ℕ) :
    Ring.choose (r + s) k = ∑ i ∈ range (k + 1), Ring.choose r (k - i) * Ring.choose s i := by
  rw [add_comm, ring_choose_add]
  refine sum_congr rfl fun i _ => mul_comm _ _

private theorem ring_choose_mul_choose {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) {n k : ℕ} (hkn : k ≤ n) :
    Ring.choose r n * (n.choose k : R) = Ring.choose r k * Ring.choose (r - k) (n - k) := by
  simpa [nsmul_eq_mul, mul_comm] using Ring.choose_smul_choose r hkn

private theorem ring_choose_add_mul_choose {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (n k : ℕ) :
    Ring.choose r (n + k) * ((n + k).choose n : R) = Ring.choose r n * Ring.choose (r - n) k := by
  simpa [Nat.add_sub_cancel_left] using
    ring_choose_mul_choose r (n := n + k) (k := n) (Nat.le_add_right n k)

private theorem ring_choose_step {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n := by
  have h := ring_choose_mul_choose r (n := n + 1) (k := n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right] at h
  calc
    ((n + 1 : ℕ) : R) * Ring.choose r (n + 1)
      = Ring.choose r (n + 1) * ((n + 1 : ℕ) : R) := mul_comm _ _
    _ = Ring.choose r n * (r - n) := h
    _ = (r - n) * Ring.choose r n := mul_comm _ _

-- Shared triple-binomial identity used for both Santos's Lemma 9 and Theorem 16.
private theorem sum_choose_choose_choose_eq {R : Type*} [CommRing R] [BinomialRing R]
    (p b : ℕ) (u v : R) :
    (∑ a ∈ range (b + 1),
      Ring.choose (p + b - u) a * Ring.choose u (b - a) * Ring.choose (v + u + a) (p + b)) =
      Ring.choose (v + u) p * Ring.choose (v + b) b := by
  have hexpand : ∀ a ∈ range (b + 1),
      Ring.choose (v + u + a) (p + b) =
        ∑ r ∈ range (b + 1), Ring.choose (v + u) (p + b - r) * Ring.choose (a : R) r := by
    intro a ha
    rw [mem_range] at ha
    rw [ring_choose_add_symm (v + u) (a : R) (p + b)]
    symm
    apply sum_subset (range_mono (by omega : b + 1 ≤ p + b + 1))
    intro r _ hr
    rw [mem_range, not_lt] at hr
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : a < r), Nat.cast_zero, mul_zero]
  calc
    (∑ a ∈ range (b + 1),
        Ring.choose (p + b - u) a * Ring.choose u (b - a) * Ring.choose (v + u + a) (p + b))
      = ∑ a ∈ range (b + 1), ∑ r ∈ range (b + 1),
          Ring.choose (p + b - u) a * Ring.choose u (b - a) *
            (Ring.choose (v + u) (p + b - r) * Ring.choose (a : R) r) := by
        refine sum_congr rfl fun a ha => ?_
        rw [hexpand a ha, mul_sum]
    _ = ∑ r ∈ range (b + 1), Ring.choose (v + u) (p + b - r) *
          ∑ a ∈ range (b + 1),
            (Ring.choose (p + b - u) a * Ring.choose (a : R) r) * Ring.choose u (b - a) := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => by ring
    _ = ∑ r ∈ range (b + 1), Ring.choose (v + u) (p + b - r) *
          (Ring.choose (p + b - u) r * Ring.choose ((p : R) + (b : R) - (r : R)) (b - r)) := by
        refine sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        congr 1
        have hinner :
            (∑ a ∈ range (b + 1),
              (Ring.choose (p + b - u) a * Ring.choose (a : R) r) * Ring.choose u (b - a)) =
              ∑ t ∈ range (b - r + 1),
                Ring.choose (p + b - u) r *
                  (Ring.choose (p + b - u - r) t * Ring.choose u (b - r - t)) := by
          rw [← sum_filter_add_sum_filter_not (range (b + 1)) (fun a => r ≤ a)]
          have hzero :
              (∑ a ∈ (range (b + 1)).filter (fun a => ¬ r ≤ a),
                (Ring.choose (p + b - u) a * Ring.choose (a : R) r) *
                  Ring.choose u (b - a)) = 0 := by
            refine sum_eq_zero fun a ha => ?_
            rw [mem_filter] at ha
            rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : a < r), Nat.cast_zero,
              mul_zero, zero_mul]
          rw [hzero, add_zero]
          refine sum_nbij' (fun a => a - r) (fun t => t + r) ?_ ?_ ?_ ?_ ?_
          · intro a ha
            simp only [mem_filter, mem_range] at ha ⊢
            omega
          · intro t ht
            simp only [mem_filter, mem_range] at ht ⊢
            omega
          · intro a ha
            simp only [mem_filter, mem_range] at ha
            omega
          · intro t _
            omega
          · intro a ha
            simp only [mem_filter, mem_range] at ha
            rw [Ring.choose_natCast, ring_choose_mul_choose (p + b - u) ha.2,
              show b - a = b - r - (a - r) by omega]
            ring
        rw [hinner, ← mul_sum, ← ring_choose_add]
        congr 2
        ring
    _ = ∑ r ∈ range (b + 1),
          Ring.choose (v + u) p *
            (Ring.choose (v + u - p) (b - r) * Ring.choose (p + b - u) r) := by
        refine sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        have h1 : Ring.choose (v + u) (p + b - r) * Ring.choose ((p + b - r : ℕ) : R) (b - r) =
            Ring.choose (v + u) p * Ring.choose (v + u - p) (b - r) := by
          have hsum : p + (b - r) = p + b - r := by omega
          rw [Ring.choose_natCast, ← hsum, ← Nat.choose_symm_add]
          exact ring_choose_add_mul_choose (v + u) p (b - r)
        have hcast : ((p + b - r : ℕ) : R) = (p : R) + (b : R) - (r : R) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
        rw [hcast] at h1
        calc
          Ring.choose (v + u) (p + b - r) *
              (Ring.choose (p + b - u) r * Ring.choose ((p : R) + b - r) (b - r))
            = (Ring.choose (v + u) (p + b - r) * Ring.choose ((p : R) + b - r) (b - r)) *
                Ring.choose (p + b - u) r := by ring
          _ = Ring.choose (v + u) p *
                (Ring.choose (v + u - p) (b - r) * Ring.choose (p + b - u) r) := by
              rw [h1]; ring
    _ = Ring.choose (v + u) p * Ring.choose (v + b) b := by
        rw [← mul_sum, ← ring_choose_add_symm]
        congr 2
        ring

private theorem factorial_mul_choose_eq_sum_stirlingFirst {K : Type*} [Field K] [CharZero K]
    (i : ℕ) (x : K) :
    (i.factorial : K) * Ring.choose x i =
      ∑ d ∈ range (i + 1), (-1 : K) ^ (i - d) * (Nat.stirlingFirst i d : K) * x ^ d := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : ((i + 1).factorial : K) * Ring.choose x (i + 1) =
        (x - (i : K)) * ((i.factorial : K) * Ring.choose x i) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc
        ((i + 1 : ℕ) : K) * (i.factorial : K) * Ring.choose x (i + 1)
          = (i.factorial : K) * (((i + 1 : ℕ) : K) * Ring.choose x (i + 1)) := by ring
        _ = (i.factorial : K) * ((x - (i : K)) * Ring.choose x i) := by
            rw [ring_choose_step]
        _ = (x - (i : K)) * ((i.factorial : K) * Ring.choose x i) := by ring
    rw [hstep, ih, sub_mul, mul_sum, mul_sum]
    have h1 :
        (∑ d ∈ range (i + 1),
          x * ((-1 : K) ^ (i - d) * (Nat.stirlingFirst i d : K) * x ^ d)) =
        ∑ d ∈ range (i + 2),
          if d = 0 then 0
          else (-1 : K) ^ (i + 1 - d) * (Nat.stirlingFirst i (d - 1) : K) * x ^ d := by
      symm
      rw [sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine sum_congr rfl fun d _ => ?_
      rw [pow_succ', show i + 1 - (d + 1) = i - d by omega]
      ring
    have h2 : (∑ d ∈ range (i + 1),
        (i : K) * ((-1 : K) ^ (i - d) * (Nat.stirlingFirst i d : K) * x ^ d)) =
        ∑ d ∈ range (i + 2),
          (i : K) * (-1 : K) ^ (i - d) * (Nat.stirlingFirst i d : K) * x ^ d := by
      symm
      rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self i)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun d _ => by ring
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_range] at hd
    cases d with
    | zero =>
      simp only [↓reduceIte, zero_sub, pow_zero, mul_one, Nat.sub_zero,
        Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero]
      cases i with
      | zero => simp
      | succ i => simp [Nat.stirlingFirst_succ_zero]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ,
        Nat.cast_add, Nat.cast_mul]
      have hpow : (-1 : K) ^ (i + 1 - (d + 1)) = (-1 : K) ^ (i - d) := by
        congr 1; omega
      by_cases hdi : d < i
      · have hpow' : (-1 : K) ^ (i - d) = -((-1 : K) ^ (i - (d + 1))) := by
          rw [show i - d = (i - (d + 1)) + 1 by omega, pow_succ]
          ring
        rw [hpow, hpow']
        ring
      · have hzero : Nat.stirlingFirst i (d + 1) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        rw [hzero, Nat.cast_zero, hpow]
        ring

private theorem ring_choose_eq_sum_stirlingFirst {K : Type*} [Field K] [CharZero K]
    (i : ℕ) (x : K) :
    Ring.choose x i =
      ∑ d ∈ range (i + 1),
        (-1 : K) ^ (i - d) / (i.factorial : K) * (Nat.stirlingFirst i d : K) * x ^ d := by
  have hfac : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h := factorial_mul_choose_eq_sum_stirlingFirst i x
  calc
    Ring.choose x i = (i.factorial : K)⁻¹ * ((i.factorial : K) * Ring.choose x i) := by
      field_simp
    _ = (i.factorial : K)⁻¹ *
          ∑ d ∈ range (i + 1), (-1 : K) ^ (i - d) * (Nat.stirlingFirst i d : K) * x ^ d := by
      rw [h]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      field_simp

/-! ## The bishop -/

private noncomputable def doubleChoosePoly (q : ℕ) : Polynomial ℂ :=
  ∑ b ∈ range (q + 1),
    Polynomial.C ((2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ)) *
      (Polynomial.C ((b.factorial : ℂ)⁻¹) *
        ∏ t ∈ range b, (2 * Polynomial.X - Polynomial.C ((2 * q - b + t : ℕ) : ℂ)))

private theorem eval_doubleChoosePoly (q : ℕ) (x : ℂ) :
    (doubleChoosePoly q).eval x =
      ∑ b ∈ range (q + 1),
        (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (2 * x - 2 * q + b) b := by
  change Polynomial.evalRingHom x (doubleChoosePoly q) = _
  simp only [doubleChoosePoly, map_sum, map_mul, map_prod, map_sub, map_ofNat,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  congr 1
  have hfac : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hprod : (b.factorial : ℂ) * Ring.choose (2 * x - 2 * q + b) b =
      ∏ t ∈ range b, (2 * x - ((2 * q - b + t : ℕ) : ℂ)) := by
    have hpoch : ∀ (r : ℂ) (n : ℕ),
        (n.factorial : ℂ) * Ring.choose r n = ∏ t ∈ range n, (r - (t : ℂ)) := by
      intro r n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ]
        calc
          ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) * Ring.choose r (n + 1)
            = (n.factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * Ring.choose r (n + 1)) := by ring
          _ = (n.factorial : ℂ) * ((r - (n : ℂ)) * Ring.choose r n) := by
              rw [ring_choose_step]
          _ = (∏ t ∈ range n, (r - (t : ℂ))) * (r - (n : ℂ)) := by
              rw [← ihn]; ring
    rw [hpoch]
    refine prod_congr rfl fun t _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega : b ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [← hprod]
  field_simp

private noncomputable def scaledChoosePoly (q : ℕ) : Polynomial ℂ :=
  Polynomial.C ((2 : ℂ) ^ (2 * q) * (q.factorial : ℂ)⁻¹) *
    ∏ t ∈ range q, (Polynomial.X - Polynomial.C (t : ℂ))

private theorem eval_scaledChoosePoly (q : ℕ) (x : ℂ) :
    (scaledChoosePoly q).eval x = (2 : ℂ) ^ (2 * q) * Ring.choose x q := by
  change Polynomial.evalRingHom x (scaledChoosePoly q) = _
  simp only [scaledChoosePoly, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X]
  have hprod : (q.factorial : ℂ) * Ring.choose x q = ∏ t ∈ range q, (x - (t : ℂ)) := by
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ]
      calc
        ((q + 1 : ℕ) : ℂ) * (q.factorial : ℂ) * Ring.choose x (q + 1)
          = (q.factorial : ℂ) * (((q + 1 : ℕ) : ℂ) * Ring.choose x (q + 1)) := by ring
        _ = (q.factorial : ℂ) * ((x - (q : ℂ)) * Ring.choose x q) := by
            rw [ring_choose_step]
        _ = (∏ t ∈ range q, (x - (t : ℂ))) * (x - (q : ℂ)) := by
            rw [← ihq]; ring
  have hfac : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [← hprod]
  field_simp

private theorem doubleChoose_diff (q : ℕ) (x : ℂ) :
    (doubleChoosePoly (q + 1)).eval (x + 1) - (doubleChoosePoly (q + 1)).eval x =
      4 * ∑ b ∈ range (q + 1),
        (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (2 * x - 2 * q + b) b := by
  let Y (b : ℕ) : ℂ := Ring.choose (2 * x - 2 * q + b) b
  have hstep : ∀ b : ℕ,
      Ring.choose (2 * (x + 1) - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ)) (b + 1) -
          Ring.choose (2 * x - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ)) (b + 1) =
        2 * Y b - (if b = 0 then 0 else Y (b - 1)) := by
    intro b
    have hA : 2 * (x + 1) - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ) =
        (2 * x - 2 * q + b) + 1 := by push_cast; ring
    have hB : 2 * x - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ) =
        (2 * x - 2 * q + b) - 1 := by push_cast; ring
    rw [hA, hB]
    have h1 := Ring.choose_succ_succ (2 * x - 2 * q + b) b
    have h2 := Ring.choose_succ_succ (2 * x - 2 * q + b - 1) b
    rw [sub_add_cancel] at h2
    have hdiff : Ring.choose (2 * x - 2 * q + b + 1) (b + 1) -
        Ring.choose (2 * x - 2 * q + b - 1) (b + 1) =
        Y b + Ring.choose (2 * x - 2 * q + b - 1) b := by
      dsimp [Y]
      linear_combination h1 + h2
    rw [hdiff]
    cases b with
    | zero =>
      simp [Y]
      ring
    | succ b =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h3 := Ring.choose_succ_succ (2 * x - 2 * q + b) b
      have harg : 2 * x - 2 * q + ((b + 1 : ℕ) : ℂ) - 1 = 2 * x - 2 * q + b := by
        push_cast; ring
      have harg2 : 2 * x - 2 * q + b + 1 = 2 * x - 2 * q + ((b + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [harg]
      dsimp [Y]
      rw [← harg2]
      linear_combination -h3
  rw [eval_doubleChoosePoly, eval_doubleChoosePoly, ← sum_sub_distrib, sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Ring.choose_zero_right, sub_self, add_zero]
  have hrewrite :
      (∑ b ∈ range (q + 1),
        ((2 : ℂ) ^ (b + 1) * ((2 * (q + 1) - (b + 1)).choose (q + 1) : ℂ) *
            Ring.choose (2 * (x + 1) - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ)) (b + 1) -
          (2 : ℂ) ^ (b + 1) * ((2 * (q + 1) - (b + 1)).choose (q + 1) : ℂ) *
            Ring.choose (2 * x - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 : ℕ) : ℂ)) (b + 1))) =
      (∑ b ∈ range (q + 1),
        (2 : ℂ) ^ (b + 2) * ((2 * q + 1 - b).choose (q + 1) : ℂ) * Y b) -
      (∑ b ∈ range (q + 1),
        if b = 0 then 0
        else (2 : ℂ) ^ (b + 1) * ((2 * q + 1 - b).choose (q + 1) : ℂ) * Y (b - 1)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sub, hstep b, show 2 * (q + 1) - (b + 1) = 2 * q + 1 - b by omega]
    split_ifs <;> · rw [pow_succ]; ring
  rw [hrewrite]
  have hshift :
      (∑ b ∈ range (q + 1),
        if b = 0 then 0
        else (2 : ℂ) ^ (b + 1) * ((2 * q + 1 - b).choose (q + 1) : ℂ) * Y (b - 1)) =
      ∑ b ∈ range (q + 1),
        (2 : ℂ) ^ (b + 2) * ((2 * q - b).choose (q + 1) : ℂ) * Y b := by
    rw [sum_range_succ', sum_range_succ _ q]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    have hlast : (2 * q - q).choose (q + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hlast, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun b _ => ?_
    rw [show 2 * q + 1 - (b + 1) = 2 * q - b by omega]
  rw [hshift, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  have hpascal : ((2 * q + 1 - b).choose (q + 1) : ℂ) - ((2 * q - b).choose (q + 1) : ℂ) =
      ((2 * q - b).choose q : ℂ) := by
    have hnat : (2 * q + 1 - b).choose (q + 1) =
        (2 * q - b).choose q + (2 * q - b).choose (q + 1) := by
      rw [show 2 * q + 1 - b = (2 * q - b) + 1 by omega, Nat.choose_succ_succ]
    have hcast : ((2 * q + 1 - b).choose (q + 1) : ℂ) =
        ((2 * q - b).choose q : ℂ) + ((2 * q - b).choose (q + 1) : ℂ) := by
      exact_mod_cast hnat
    linear_combination hcast
  have hpow : (2 : ℂ) ^ (b + 2) = 4 * (2 : ℂ) ^ b := by
    rw [pow_add]
    norm_num
    ring
  calc
    (2 : ℂ) ^ (b + 2) * ((2 * q + 1 - b).choose (q + 1) : ℂ) * Y b -
        (2 : ℂ) ^ (b + 2) * ((2 * q - b).choose (q + 1) : ℂ) * Y b
      = (2 : ℂ) ^ (b + 2) *
          (((2 * q + 1 - b).choose (q + 1) : ℂ) - ((2 * q - b).choose (q + 1) : ℂ)) * Y b := by
        ring
    _ = 4 * ((2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) * Y b) := by
        rw [hpascal, hpow]
        ring

private theorem sum_doubleChoose_eq (q : ℕ) (x : ℂ) :
    (∑ b ∈ range (q + 1),
      (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (2 * x - 2 * q + b) b) =
      (2 : ℂ) ^ (2 * q) * Ring.choose x q := by
  have hpoly : doubleChoosePoly q = scaledChoosePoly q := by
    induction q with
    | zero =>
      simp [doubleChoosePoly, scaledChoosePoly]
    | succ q ih =>
      let Q : Polynomial ℂ := doubleChoosePoly (q + 1) - scaledChoosePoly (q + 1)
      have hdiff : ∀ y : ℂ, Q.eval (y + 1) = Q.eval y := by
        intro y
        have hd : (doubleChoosePoly (q + 1)).eval (y + 1) -
            (doubleChoosePoly (q + 1)).eval y =
            4 * (doubleChoosePoly q).eval y := by
          simpa [eval_doubleChoosePoly] using doubleChoose_diff q y
        have hs : (scaledChoosePoly (q + 1)).eval (y + 1) -
            (scaledChoosePoly (q + 1)).eval y =
            4 * (scaledChoosePoly q).eval y := by
          rw [eval_scaledChoosePoly, eval_scaledChoosePoly, eval_scaledChoosePoly,
            Ring.choose_succ_succ y q]
          rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]
          norm_num
          ring
        have heq : (doubleChoosePoly q).eval y = (scaledChoosePoly q).eval y := by
          rw [ih]
        simp only [Q, Polynomial.eval_sub]
        linear_combination hd - hs + 4 * heq
      have hbase : Q.eval (q : ℂ) = 0 := by
        simp only [Q, Polynomial.eval_sub, eval_doubleChoosePoly, eval_scaledChoosePoly]
        have hrhs : Ring.choose (q : ℂ) (q + 1) = 0 := by
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.cast_zero]
        rw [hrhs, mul_zero, sub_zero]
        rw [sum_range_succ', sum_range_succ']
        have hrest :
            (∑ b ∈ range q,
              (2 : ℂ) ^ (b + 1 + 1) * ((2 * (q + 1) - (b + 1 + 1)).choose (q + 1) : ℂ) *
                Ring.choose (2 * (q : ℂ) - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 + 1 : ℕ) : ℂ))
                  (b + 1 + 1)) = 0 := by
          refine sum_eq_zero fun b _ => ?_
          have harg : 2 * (q : ℂ) - 2 * ((q + 1 : ℕ) : ℂ) + ((b + 1 + 1 : ℕ) : ℂ) = (b : ℂ) := by
            push_cast; ring
          rw [harg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : b < b + 1 + 1),
            Nat.cast_zero, mul_zero]
        rw [hrest, zero_add]
        simp only [Nat.cast_zero, add_zero, zero_add, Ring.choose_zero_right, mul_one, pow_zero,
          one_mul, Nat.sub_zero, pow_one, Nat.cast_one, Ring.choose_one_right]
        have harg1 : 2 * (q : ℂ) - 2 * ((q + 1 : ℕ) : ℂ) + 1 = -1 := by push_cast; ring
        rw [harg1, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
        have hcentral : ((2 * (q + 1)).choose (q + 1) : ℂ) =
            2 * ((2 * q + 1).choose (q + 1) : ℂ) := by
          have hnat : (2 * (q + 1)).choose (q + 1) = 2 * (2 * q + 1).choose (q + 1) := by
            rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.choose_succ_succ,
              Nat.choose_symm_of_eq_add (show 2 * q + 1 = q + (q + 1) by omega)]
            simp only [Nat.succ_eq_add_one]
            omega
          exact_mod_cast hnat
        rw [hcentral]
        ring
      have hroots : ∀ n : ℕ, Q.eval ((q + n : ℕ) : ℂ) = 0 := by
        intro n
        induction n with
        | zero => simpa using hbase
        | succ n ihn =>
          rw [show ((q + (n + 1) : ℕ) : ℂ) = ((q + n : ℕ) : ℂ) + 1 by push_cast; ring,
            hdiff, ihn]
      have hQ0 : Q = 0 := by
        by_contra hne
        have hcard : (range (Q.natDegree + 1)).card ≤ Q.roots.card := by
          have hsub : (range (Q.natDegree + 1)).image (fun n : ℕ => ((q + n : ℕ) : ℂ)) ⊆
              Q.roots.toFinset := by
            intro z hz
            obtain ⟨n, _, rfl⟩ := mem_image.mp hz
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots n))
          have hinj : Function.Injective (fun n : ℕ => ((q + n : ℕ) : ℂ)) := by
            intro a b hab
            have : (q + a : ℕ) = q + b := Nat.cast_injective hab
            omega
          calc
            (range (Q.natDegree + 1)).card
              = ((range (Q.natDegree + 1)).image (fun n : ℕ => ((q + n : ℕ) : ℂ))).card :=
                (card_image_of_injective _ hinj).symm
            _ ≤ Q.roots.toFinset.card := card_le_card hsub
            _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        have hle := Polynomial.card_roots' Q
        rw [card_range] at hcard
        omega
      exact sub_eq_zero.mp hQ0
  simpa only [eval_doubleChoosePoly, eval_scaledChoosePoly] using
    congrArg (fun P => Polynomial.eval x P) hpoly

/-- **Santos's expansion of a product of binomial coefficients.** For natural numbers $p$, $q$
and complex numbers $x$, $z$,
$$\binom{2x + z - q}{p} \binom{x}{q} = \sum_{i=0}^{p+q} \beta_i(p, q, z) \binom{2x + z}{i},$$
where $\beta_i(p, q, z)$ are Santos's coefficients and, for complex $w$ and natural $n$,
$\binom{w}{n} = w(w-1)\cdots(w-n+1)/n!$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9 (`jis-2025-25.8.6-lem-9`). -/
public theorem choose_mul_choose_eq_sum_santosBeta (p q : ℕ) (x z : ℂ) :
    Ring.choose (2 * x + z - q) p * Ring.choose x q =
      ∑ i ∈ range (p + q + 1), santosBeta i p q z * Ring.choose (2 * x + z) i := by
  symm
  simp only [santosBeta]
  calc
    (∑ i ∈ range (p + q + 1),
        (1 / (2 : ℂ) ^ (2 * q) *
          ∑ b ∈ Icc (i - p) q, (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
            ∑ a ∈ range (b + 1),
              Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                Ring.choose ((a : ℂ) - q) (p + b - i)) * Ring.choose (2 * x + z) i)
      = 1 / (2 : ℂ) ^ (2 * q) *
          ∑ i ∈ range (p + q + 1), ∑ b ∈ Icc (i - p) q,
            (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
              ∑ a ∈ range (b + 1),
                Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                  (Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose (2 * x + z) i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun b _ => ?_
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun a _ => by ring
    _ = 1 / (2 : ℂ) ^ (2 * q) *
          ∑ b ∈ range (q + 1), (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
            ∑ a ∈ range (b + 1),
              Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                ∑ i ∈ range (p + b + 1),
                  Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose (2 * x + z) i := by
        congr 1
        have hswap :
            (∑ i ∈ range (p + q + 1), ∑ b ∈ Icc (i - p) q,
              (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
                ∑ a ∈ range (b + 1),
                  Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                    (Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose (2 * x + z) i)) =
            ∑ b ∈ range (q + 1), ∑ i ∈ range (p + b + 1),
              (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
                ∑ a ∈ range (b + 1),
                  Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                    (Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose (2 * x + z) i) := by
          rw [sum_sigma', sum_sigma']
          refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
            (fun _ _ => rfl)
          · rintro ⟨i, b⟩ h
            simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
            omega
          · rintro ⟨b, i⟩ h
            simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
            omega
          · rintro ⟨i, b⟩ _; rfl
          · rintro ⟨b, i⟩ _; rfl
        rw [hswap]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum]
    _ = 1 / (2 : ℂ) ^ (2 * q) *
          ∑ b ∈ range (q + 1), (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
            (Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b) := by
        congr 1
        refine sum_congr rfl fun b _ => ?_
        congr 1
        have hinner :
            (∑ a ∈ range (b + 1),
              Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a) *
                ∑ i ∈ range (p + b + 1),
                  Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose (2 * x + z) i) =
            ∑ a ∈ range (b + 1),
              Ring.choose ((p : ℂ) + b - ((q : ℂ) + z)) a * Ring.choose ((q : ℂ) + z) (b - a) *
                Ring.choose ((2 * x - 2 * q) + ((q : ℂ) + z) + a) (p + b) := by
          refine sum_congr rfl fun a _ => ?_
          rw [← ring_choose_add_symm]
          rw [show (p : ℂ) + b - q - z = (p : ℂ) + b - ((q : ℂ) + z) by ring,
            show ((a : ℂ) - q) + (2 * x + z) = (2 * x - 2 * q) + ((q : ℂ) + z) + a by ring]
        rw [hinner, sum_choose_choose_choose_eq]
        congr 2
        ring
    _ = Ring.choose (2 * x + z - q) p * Ring.choose x q := by
        have hpull :
            (∑ b ∈ range (q + 1), (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
              (Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b)) =
            Ring.choose (2 * x + z - q) p *
              ∑ b ∈ range (q + 1),
                (2 : ℂ) ^ b * ((2 * q - b).choose q : ℂ) *
                  Ring.choose (2 * x - 2 * q + b) b := by
          rw [mul_sum]
          refine sum_congr rfl fun b _ => by ring
        rw [hpull, sum_doubleChoose_eq]
        have h2 : (2 : ℂ) ^ (2 * q) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp

private theorem extStirlingSecond_sub_eq_sum_associated_complex (m k q : ℕ) (hq : q ≤ m) :
    (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ) =
      if q ≤ k then
        ∑ p ∈ range (k - q + 1),
          (twoAssocStirlingSecond (p + (k - q)) p : ℂ) *
            Ring.choose ((m : ℂ) - q) (p + (k - q))
      else 0 := by
  split_ifs with hqk
  · by_cases hkm : k ≤ m
    · have h1 : (m : ℤ) - q = ((m - q : ℕ) : ℤ) := by omega
      have h2 : (m : ℤ) - k = (((m - q) - (k - q) : ℕ) : ℤ) := by omega
      rw [h1, h2, extStirlingSecond_natCast]
      have hward := stirlingSecond_sub_eq_sum_associated (m - q) (k - q) (by omega)
      have hcast : ((Nat.stirlingSecond (m - q) ((m - q) - (k - q)) : ℤ) : ℂ) =
          (∑ p ∈ range (k - q + 1),
            ((twoAssocStirlingSecond (k - q + p) p * ((m - q).choose (k - q + p) : ℤ)) : ℂ)) := by
        exact_mod_cast hward
      simpa only [Int.cast_natCast] using hcast.trans (by
        refine sum_congr rfl fun p _ => ?_
        rw [show (m : ℂ) - q = ((m - q : ℕ) : ℂ) by rw [Nat.cast_sub hq],
          Ring.choose_natCast, add_comm (k - q) p]
        push_cast
        ring)
    · have hzero : extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) = 0 := by
        simp [extStirlingSecond, hkm, show ¬ (m : ℤ) - q < 0 by omega]
      rw [hzero, Nat.cast_zero]
      symm
      refine sum_eq_zero fun p _ => ?_
      rw [show (m : ℂ) - q = ((m - q : ℕ) : ℂ) by rw [Nat.cast_sub hq],
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : m - q < p + (k - q)),
        Nat.cast_zero, mul_zero]
  · have hzero : extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) = 0 := by
      have h1 : (m : ℤ) - q = ((m - q : ℕ) : ℤ) := by omega
      by_cases hkm : k ≤ m
      · have h2 : (m : ℤ) - k = ((m - k : ℕ) : ℤ) := by omega
        rw [h1, h2, extStirlingSecond_natCast]
        exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
      · simp [extStirlingSecond, hkm, show ¬ (m : ℤ) - q < 0 by omega]
    simp [hzero]

private theorem bishopColor_sum_eq_quasi (m k x : ℕ) (z : ℂ) (hx : x ≤ m)
    (hm : 2 * (x : ℂ) + z = m) :
    (∑ q ∈ range (k + 1),
      (x.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d z * (m : ℂ) ^ d := by
  have h1 :
      (∑ q ∈ range (k + 1),
        (x.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ j ∈ range (k + 1), ∑ p ∈ range (j + 1),
        (twoAssocStirlingSecond (p + j) p : ℂ) *
          (Ring.choose (2 * (x : ℂ) + z - (k - j : ℕ)) (p + j) *
            Ring.choose (x : ℂ) (k - j)) := by
    rw [← sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    by_cases hqx : k - j ≤ x
    · rw [extStirlingSecond_sub_eq_sum_associated_complex m k (k - j) (by omega),
        ite_eq_left (by omega), show k - (k - j) = j by omega, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [hm, Ring.choose_natCast]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : x < k - j), Nat.cast_zero, zero_mul]
      symm
      refine sum_eq_zero fun p _ => ?_
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : x < k - j),
        Nat.cast_zero, mul_zero, mul_zero]
  rw [h1]
  have h2 :
      (∑ j ∈ range (k + 1), ∑ p ∈ range (j + 1),
        (twoAssocStirlingSecond (p + j) p : ℂ) *
          (Ring.choose (2 * (x : ℂ) + z - (k - j : ℕ)) (p + j) *
            Ring.choose (x : ℂ) (k - j))) =
      ∑ i ∈ range (2 * k + 1),
        (∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z) *
          Ring.choose (m : ℂ) i := by
    have hexpand :
        (∑ j ∈ range (k + 1), ∑ p ∈ range (j + 1),
          (twoAssocStirlingSecond (p + j) p : ℂ) *
            (Ring.choose (2 * (x : ℂ) + z - (k - j : ℕ)) (p + j) *
              Ring.choose (x : ℂ) (k - j))) =
        ∑ j ∈ range (k + 1), ∑ p ∈ range (j + 1), ∑ i ∈ range (p + k + 1),
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z *
            Ring.choose (m : ℂ) i := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      refine sum_congr rfl fun p _ => ?_
      rw [choose_mul_choose_eq_sum_santosBeta (p + j) (k - j) (x : ℂ) z, hm,
        show p + j + (k - j) = p + k by omega, mul_sum]
      refine sum_congr rfl fun i _ => by ring
    rw [hexpand]
    -- Reindex `(j, p, i)` to `(i, p, j)`.
    have hreidx :
        (∑ j ∈ range (k + 1), ∑ p ∈ range (j + 1), ∑ i ∈ range (p + k + 1),
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z *
            Ring.choose (m : ℂ) i) =
        ∑ i ∈ range (2 * k + 1), ∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z *
            Ring.choose (m : ℂ) i := by
      simp_rw [sum_sigma']
      refine sum_nbij'
        (fun a => ⟨a.2.2, ⟨a.2.1, a.1⟩⟩)
        (fun b => ⟨b.2.2, ⟨b.2.1, b.1⟩⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨j, ⟨p, i⟩⟩ h
        simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
        omega
      · rintro ⟨i, ⟨p, j⟩⟩ h
        simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
        omega
      · rintro ⟨j, ⟨p, i⟩⟩ _; rfl
      · rintro ⟨i, ⟨p, j⟩⟩ _; rfl
    rw [hreidx]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
  rw [h2]
  -- Expand `Ring.choose (m : ℂ) i` in powers of `m` and swap `i` and `d`.
  have h3 :
      (∑ i ∈ range (2 * k + 1),
        (∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z) *
          Ring.choose (m : ℂ) i) =
      ∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        ((-1 : ℂ) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) *
          (∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
            (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z)) *
          (m : ℂ) ^ d := by
    refine sum_congr rfl fun i _ => ?_
    rw [ring_choose_eq_sum_stirlingFirst i (m : ℂ), mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [h3]
  have hswap :
      (∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        ((-1 : ℂ) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) *
          (∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
            (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z)) *
          (m : ℂ) ^ d) =
      ∑ d ∈ range (2 * k + 1), ∑ i ∈ Icc d (2 * k),
        ((-1 : ℂ) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) *
          (∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
            (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z)) *
          (m : ℂ) ^ d := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun a => ⟨a.2, a.1⟩) (fun b => ⟨b.2, b.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i, d⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · rintro ⟨d, i⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · rintro ⟨i, d⟩ _; rfl
    · rintro ⟨d, i⟩ _; rfl
  rw [hswap]
  refine sum_congr rfl fun d _ => ?_
  rw [bishopColorQuasiCoeff, sum_mul]

/-- **Quasi-polynomial formula for bishops on white squares.** Write $R_W(m, k)$ for the number of
placements of $k$ nonattacking bishops on the white squares (those $(i, j)$ with $i + j$ even) of
the $m \times m$ board $[1, m]^2$, $\pi(m) \in \lbrace 0, 1 \rbrace$ for the remainder of $m$
modulo $2$, and $c_{k,d}(z) \in \mathbb{C}$ for the constituent coefficient of the bishop colour
quasi-polynomials (defined for natural $k, d$ and complex $z$). For all natural numbers $m$ and
$k$, as complex numbers,

$$
R_W(m, k) = \sum_{d=0}^{2k} c_{k,d}\bigl(-\pi(m)\bigr)\, m^d.
$$

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`). -/
public theorem bishopsWhite_eq_quasi (m k : ℕ) :
    (bishopsWhite m k : ℂ) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d (-((m % 2 : ℕ) : ℂ)) * (m : ℂ) ^ d := by
  rw [bishopsWhite_eq_sum]
  push_cast
  apply bishopColor_sum_eq_quasi m k ((m + 1) / 2) (-((m % 2 : ℕ) : ℂ)) (by omega)
  have hnat : 2 * ((m + 1) / 2) = m + m % 2 := by omega
  have hcast : (2 : ℂ) * (((m + 1) / 2 : ℕ) : ℂ) = (m : ℂ) + ((m % 2 : ℕ) : ℂ) := by
    exact_mod_cast hnat
  linear_combination hcast

/-- **Quasi-polynomial formula for bishops on the black squares.** Let $R_K(m, k)$ be the
number of nonattacking placements of $k$ bishops on the black squares $(i, j)$, with $i + j$
odd, of the board $\{1, \dots, m\}^2$, and let $c_{k,d}(z)$ be the constituent coefficients of
the bishop quasi-polynomials. For all natural numbers $m$ and $k$,
$$R_K(m, k) = \sum_{d=0}^{2k} c_{k,d}(\pi(m)) \, m^d$$
in $\mathbb{C}$, where $\pi(m) \in \{0, 1\}$ is the remainder of $m$ modulo $2$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`). -/
public theorem bishopsBlack_eq_quasi (m k : ℕ) :
    (bishopsBlack m k : ℂ) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d ((m % 2 : ℕ) : ℂ) * (m : ℂ) ^ d := by
  rw [bishopsBlack_eq_sum]
  push_cast
  apply bishopColor_sum_eq_quasi m k (m / 2) ((m % 2 : ℕ) : ℂ) (by omega)
  have hnat : 2 * (m / 2) + m % 2 = m := by omega
  exact_mod_cast hnat

private theorem bishopColorQuasiCoeff_eq_zero_of_gt (k d : ℕ) (z : ℂ) (h : 2 * k < d) :
    bishopColorQuasiCoeff k d z = 0 := by
  unfold bishopColorQuasiCoeff
  rw [Icc_eq_empty (by omega), sum_empty]

private theorem bishopsSquare_eq_conv_white_black (m k : ℕ) :
    bishopsSquare m k = ∑ j ∈ range (k + 1), bishopsWhite m j * bishopsBlack m (k - j) := by
  rw [bishopsSquare_eq_sum, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [bishopsWhite_eq_sum, bishopsBlack_eq_sum, ← sum_mul, mul_comm,
    show k - (k - j) = j by omega]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [show (m : ℤ) - k + (k - j : ℕ) = (m : ℤ) - j by omega]

/-- **Quasi-polynomial formula for bishops on a square board.** Write $B_S(m, k)$ for the number of
placements of $k$ nonattacking bishops on the $m \times m$ board $[1, m]^2$,
$\pi(m) \in \lbrace 0, 1 \rbrace$ for the remainder of $m$ modulo $2$, and
$c_{k,d}(z) \in \mathbb{C}$ for the constituent coefficient of the bishop colour quasi-polynomials
(defined for natural $k, d$ and complex $z$). For all natural numbers $m$ and $k$, as complex
numbers,

$$
B_S(m, k) = \sum_{d=0}^{2k} \Biggl( \sum_{j=0}^{k} \sum_{i=0}^{d}
c_{j,i}\bigl(-\pi(m)\bigr)\, c_{k-j,\,d-i}\bigl(\pi(m)\bigr) \Biggr) m^d.
$$

The factors $c_{j,i}(-\pi(m))$ and $c_{k-j,d-i}(\pi(m))$ are the coefficients of the corresponding
quasi-polynomial formulas for bishops on the white and on the black squares.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`). -/
public theorem bishopsSquare_eq_quasi (m k : ℕ) :
    (bishopsSquare m k : ℂ) =
      ∑ d ∈ range (2 * k + 1),
        (∑ j ∈ range (k + 1), ∑ i ∈ range (d + 1),
          bishopColorQuasiCoeff j i (-((m % 2 : ℕ) : ℂ)) *
            bishopColorQuasiCoeff (k - j) (d - i) ((m % 2 : ℕ) : ℂ)) * (m : ℂ) ^ d := by
  let zW : ℂ := -((m % 2 : ℕ) : ℂ)
  let zB : ℂ := ((m % 2 : ℕ) : ℂ)
  rw [bishopsSquare_eq_conv_white_black]
  push_cast
  have hprod : ∀ j ∈ range (k + 1),
      (bishopsWhite m j : ℂ) * (bishopsBlack m (k - j) : ℂ) =
        ∑ d ∈ range (2 * k + 1),
          (∑ i ∈ range (d + 1),
            bishopColorQuasiCoeff j i zW * bishopColorQuasiCoeff (k - j) (d - i) zB) *
            (m : ℂ) ^ d := by
    intro j hj
    rw [mem_range] at hj
    rw [bishopsWhite_eq_quasi m j, bishopsBlack_eq_quasi m (k - j)]
    have hmul :
        (∑ i ∈ range (2 * j + 1), bishopColorQuasiCoeff j i zW * (m : ℂ) ^ i) *
          (∑ l ∈ range (2 * (k - j) + 1), bishopColorQuasiCoeff (k - j) l zB * (m : ℂ) ^ l) =
        ∑ i ∈ range (2 * j + 1), ∑ l ∈ range (2 * (k - j) + 1),
          bishopColorQuasiCoeff j i zW * bishopColorQuasiCoeff (k - j) l zB *
            (m : ℂ) ^ (i + l) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [pow_add]
      ring
    rw [hmul]
    symm
    have hexpand :
        (∑ d ∈ range (2 * k + 1),
          (∑ i ∈ range (d + 1),
            bishopColorQuasiCoeff j i zW * bishopColorQuasiCoeff (k - j) (d - i) zB) *
            (m : ℂ) ^ d) =
        ∑ d ∈ range (2 * k + 1), ∑ i ∈ range (d + 1),
          bishopColorQuasiCoeff j i zW * bishopColorQuasiCoeff (k - j) (d - i) zB *
            (m : ℂ) ^ d := by
      refine sum_congr rfl fun d _ => by rw [sum_mul]
    rw [hexpand, sum_sigma', sum_sigma']
    have hfilt :
        (∑ x ∈ (range (2 * k + 1)).sigma (fun d => range (d + 1)),
          bishopColorQuasiCoeff j x.2 zW * bishopColorQuasiCoeff (k - j) (x.1 - x.2) zB *
            (m : ℂ) ^ x.1) =
        ∑ x ∈ ((range (2 * k + 1)).sigma (fun d => range (d + 1))).filter
            (fun x => x.2 ≤ 2 * j ∧ x.1 - x.2 ≤ 2 * (k - j)),
          bishopColorQuasiCoeff j x.2 zW * bishopColorQuasiCoeff (k - j) (x.1 - x.2) zB *
            (m : ℂ) ^ x.1 := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hxf => ?_
      rw [mem_filter, not_and_or] at hxf
      rcases hxf with h | h
      · exact (h hx).elim
      · rw [not_and_or, not_le, not_le] at h
        rcases h with h | h
        · rw [bishopColorQuasiCoeff_eq_zero_of_gt j x.2 zW h, zero_mul, zero_mul]
        · rw [bishopColorQuasiCoeff_eq_zero_of_gt (k - j) (x.1 - x.2) zB h, mul_zero, zero_mul]
    rw [hfilt]
    symm
    refine sum_nbij' (fun a => ⟨a.1 + a.2, a.1⟩) (fun b => ⟨b.2, b.1 - b.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, l⟩ h
      simp only [mem_sigma, mem_range, mem_filter] at h ⊢
      omega
    · rintro ⟨d, i⟩ h
      simp only [mem_sigma, mem_range, mem_filter] at h ⊢
      omega
    · rintro ⟨i, l⟩ _
      simp
    · rintro ⟨d, i⟩ h
      simp only [mem_sigma, mem_range, mem_filter] at h
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
    · rintro ⟨i, l⟩ _
      simp
  rw [sum_congr rfl hprod, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]

/-! ## The anassa -/

private noncomputable def anassaInner (n j : ℕ) : ℚ :=
  ∑ r ∈ range (n + 1), Ring.choose ((r : ℚ) - 1) j * (n.choose r : ℚ)

private theorem anassaInner_zero_right (n : ℕ) : anassaInner n 0 = (2 : ℚ) ^ n := by
  simp only [anassaInner, Ring.choose_zero_right, one_mul]
  exact_mod_cast Nat.sum_range_choose n

private theorem anassaInner_zero_left (j : ℕ) : anassaInner 0 j = (-1 : ℚ) ^ j := by
  rw [anassaInner, zero_add, range_one, sum_singleton]
  simp only [Nat.cast_zero, zero_sub, Nat.choose_self, Nat.cast_one, mul_one]
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ring_choose_step (-1 : ℚ) j
    have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [ih] at h
    have hmul : ((j + 1 : ℕ) : ℚ) * Ring.choose (-1 : ℚ) (j + 1) =
        ((j + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ (j + 1) := by
      rw [h, pow_succ]
      push_cast
      ring
    exact mul_left_cancel₀ hne hmul

private theorem anassaInner_succ_succ (n j : ℕ) :
    anassaInner (n + 1) (j + 1) = 2 * anassaInner n (j + 1) + anassaInner n j := by
  unfold anassaInner
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hpascal :
      (∑ r ∈ range (n + 1),
        Ring.choose (((r + 1 : ℕ) : ℚ) - 1) (j + 1) * ((n + 1).choose (r + 1) : ℚ)) =
      (∑ r ∈ range (n + 1),
        Ring.choose ((r : ℚ)) (j + 1) * (n.choose r : ℚ)) +
      (∑ r ∈ range (n + 1),
        Ring.choose ((r : ℚ)) (j + 1) * (n.choose (r + 1) : ℚ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [show ((r + 1 : ℕ) : ℚ) - 1 = (r : ℚ) by push_cast; ring, Nat.choose_succ_succ,
      Nat.cast_add]
    ring
  rw [hpascal]
  have h1 :
      (∑ r ∈ range (n + 1), Ring.choose (r : ℚ) (j + 1) * (n.choose r : ℚ)) =
      (∑ r ∈ range (n + 1), Ring.choose ((r : ℚ) - 1) (j + 1) * (n.choose r : ℚ)) +
      (∑ r ∈ range (n + 1), Ring.choose ((r : ℚ) - 1) j * (n.choose r : ℚ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have hp := Ring.choose_succ_succ ((r : ℚ) - 1) j
    rw [sub_add_cancel] at hp
    rw [hp]
    ring
  have h2 :
      (∑ r ∈ range (n + 1), Ring.choose (r : ℚ) (j + 1) * (n.choose (r + 1) : ℚ)) +
        Ring.choose (-1 : ℚ) (j + 1) =
      ∑ r ∈ range (n + 1), Ring.choose ((r : ℚ) - 1) (j + 1) * (n.choose r : ℚ) := by
    rw [sum_range_succ' (fun r => Ring.choose ((r : ℚ) - 1) (j + 1) * (n.choose r : ℚ)) n,
      sum_range_succ (fun r => Ring.choose (r : ℚ) (j + 1) * (n.choose (r + 1) : ℚ)) n]
    simp only [Nat.cast_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [show ((r + 1 : ℕ) : ℚ) - 1 = (r : ℚ) by push_cast; ring]
  linarith

private def anassaCoeff (k j : ℕ) : ℚ :=
  (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
    ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))

private theorem anassaCoeff_eq_zero_of_gt (k j : ℕ) (hjk : j ≤ k) (h : (k + 1) / 2 < j) :
    anassaCoeff k j = 0 := by
  unfold anassaCoeff
  have hj : j ≠ 0 := by omega
  simp only [hj, ↓reduceIte]
  rw [Nat.choose_eq_zero_of_lt (by omega : k - j < j - 1),
    Nat.choose_eq_zero_of_lt (by omega : k - j + 1 < j)]
  simp

private theorem anassaInner_sum_eq_anassaCoeff (k j : ℕ) (hj : j ≤ k) :
    anassaInner (k - j) j + (if j = 0 then 0 else anassaInner (k - j + 1) (j - 1)) =
      anassaCoeff k j := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    cases j with
    | zero =>
      simp [anassaInner_zero_right, anassaCoeff]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · -- Case `k = j + 1`.
        cases j with
        | zero =>
          simp [anassaInner_zero_left, anassaInner_zero_right, anassaCoeff]
          norm_num
        | succ j =>
          rw [Nat.sub_self, zero_add, anassaInner_zero_left,
            show (1 : ℕ) = 0 + 1 by rfl, anassaInner_succ_succ,
            anassaInner_zero_left, anassaInner_zero_left, anassaCoeff]
          have h1 : (j + 1 + 1 - (j + 1 + 1)).choose (j + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have h2 : (j + 1 + 1 - (j + 1 + 1) + 1).choose (j + 1 + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1, h2, Nat.cast_zero,
            add_zero, mul_zero]
          rw [pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j]
          ring
      · -- Case `j + 1 < k`, so `k = k' + 1` with `j + 1 ≤ k'`.
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        cases j with
        | zero =>
          -- `j' = 1`, `k = k' + 1 ≥ 2`.
          have hsub : k' + 1 - 1 = k' := by omega
          rw [hsub, anassaInner_zero_right]
          have hstep : anassaInner k' 1 = (k' : ℚ) * (2 : ℚ) ^ (k' - 1) - (2 : ℚ) ^ k' := by
            clear ih hlt hsub hj
            induction k' with
            | zero => simp [anassaInner_zero_left]
            | succ n ihn =>
              rw [anassaInner_succ_succ, anassaInner_zero_right, ihn]
              cases n with
              | zero => simp; norm_num
              | succ n =>
                rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ (2 : ℚ) (n + 1),
                  pow_succ (2 : ℚ) n]
                push_cast
                ring
          rw [hstep, anassaCoeff]
          simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
            Nat.choose_zero_right, Nat.cast_one, hsub, Nat.choose_one_right]
          have hpow : (2 : ℚ) ^ (((k' + 1 : ℕ) : ℤ) - 2 * 1) =
              (2 : ℚ) ^ (k' - 1) := by
            cases k' with
            | zero => omega
            | succ n =>
              rw [show ((n + 1 + 1 : ℕ) : ℤ) - 2 * 1 = (n : ℤ) by omega,
                zpow_natCast, Nat.add_sub_cancel]
          rw [hpow]
          cases k' with
          | zero => omega
          | succ n =>
            rw [Nat.add_sub_cancel, pow_succ (2 : ℚ) (n + 1), pow_succ (2 : ℚ) n]
            push_cast
            ring
        | succ j =>
          -- `j' = j + 2`, `k = k' + 1` with `j + 2 ≤ k'`.
          have h1 : k' + 1 - (j + 2) = (k' - (j + 2)) + 1 := by omega
          rw [h1, anassaInner_succ_succ, anassaInner_succ_succ]
          have ih1 := ih k' (by omega) (j + 2) (by omega)
          have ih2 := ih (k' - 1) (by omega) (j + 1) (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih1 ih2
          rw [show j + 2 - 1 = j + 1 by omega] at ih1
          rw [show k' - 1 - (j + 1) = k' - (j + 2) by omega] at ih2
          have hsum :
              2 * anassaInner (k' - (j + 2)) (j + 2) + anassaInner (k' - (j + 2)) (j + 1) +
                (2 * anassaInner (k' - (j + 2) + 1) (j + 1) +
                  anassaInner (k' - (j + 2) + 1) j) =
              2 * anassaCoeff k' (j + 2) + anassaCoeff (k' - 1) (j + 1) := by
            linear_combination 2 * ih1 + ih2
          rw [hsum]
          unfold anassaCoeff
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hpow1 : (2 : ℚ) * (2 : ℚ) ^ ((k' : ℤ) - 2 * ((j + 2 : ℕ) : ℤ)) =
              (2 : ℚ) ^ (((k' + 1 : ℕ) : ℤ) - 2 * ((j + 2 : ℕ) : ℤ)) := by
            rw [show ((k' + 1 : ℕ) : ℤ) - 2 * ((j + 2 : ℕ) : ℤ) =
              1 + ((k' : ℤ) - 2 * ((j + 2 : ℕ) : ℤ)) by omega,
              zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
          have hpow2 : (2 : ℚ) ^ (((k' - 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) =
              (2 : ℚ) ^ (((k' + 1 : ℕ) : ℤ) - 2 * ((j + 2 : ℕ) : ℤ)) := by
            congr 1; omega
          have hp1 : ((k' + 1 - (j + 2)).choose (j + 1) : ℚ) =
              ((k' - (j + 2)).choose (j + 1) : ℚ) + ((k' - 1 - (j + 1)).choose j : ℚ) := by
            have hnat : (k' + 1 - (j + 2)).choose (j + 1) =
                (k' - (j + 2)).choose j + (k' - (j + 2)).choose (j + 1) := by
              rw [show k' + 1 - (j + 2) = (k' - (j + 2)) + 1 by omega, Nat.choose_succ_succ]
            rw [show k' - 1 - (j + 1) = k' - (j + 2) by omega]
            have hcast : ((k' + 1 - (j + 2)).choose (j + 1) : ℚ) =
                ((k' - (j + 2)).choose j : ℚ) + ((k' - (j + 2)).choose (j + 1) : ℚ) := by
              exact_mod_cast hnat
            linarith
          have hp2 : ((k' + 1 - (j + 2) + 1).choose (j + 2) : ℚ) =
              ((k' - (j + 2) + 1).choose (j + 2) : ℚ) +
                ((k' - 1 - (j + 1) + 1).choose (j + 1) : ℚ) := by
            have hnat : (k' + 1 - (j + 2) + 1).choose (j + 2) =
                (k' - (j + 2) + 1).choose (j + 1) + (k' - (j + 2) + 1).choose (j + 2) := by
              rw [show k' + 1 - (j + 2) + 1 = (k' - (j + 2) + 1) + 1 by omega,
                Nat.choose_succ_succ]
            rw [show k' - 1 - (j + 1) + 1 = k' - (j + 2) + 1 by omega]
            have hcast : ((k' + 1 - (j + 2) + 1).choose (j + 2) : ℚ) =
                ((k' - (j + 2) + 1).choose (j + 1) : ℚ) +
                  ((k' - (j + 2) + 1).choose (j + 2) : ℚ) := by
              exact_mod_cast hnat
            linarith
          rw [show j + 2 - 1 = j + 1 by omega, hpow2, hp1, hp2]
          linear_combination
            (((k' - (j + 2)).choose (j + 1) : ℚ) + ((k' - (j + 2) + 1).choose (j + 2) : ℚ)) *
              hpow1

private theorem extStirlingSecond_step_rat (m : ℕ) (d : ℤ) :
    (extStirlingSecond (m + 1 : ℕ) (d + 1) : ℚ) =
      (d + 1 : ℚ) * (extStirlingSecond m (d + 1) : ℚ) + (extStirlingSecond m d : ℚ) := by
  by_cases hd : 0 ≤ d
  · lift d to ℕ using hd
    simp only [← Nat.cast_succ, extStirlingSecond_natCast, Nat.stirlingSecond_succ_succ]
    push_cast
    ring
  · rcases eq_or_lt_of_le (show d + 1 ≤ 0 by omega) with h | h
    · have h1 : extStirlingSecond (m + 1 : ℕ) (d + 1) = 0 := by
        rw [h]
        exact_mod_cast Nat.stirlingSecond_succ_zero m
      have h2 : extStirlingSecond m d = 0 := by
        simp [extStirlingSecond, show ¬ (0 : ℤ) ≤ d by omega]
      have hdq : (d : ℚ) + 1 = 0 := by exact_mod_cast h
      rw [h1, h2, hdq]
      simp
    · have h1 : extStirlingSecond ((m : ℤ) + 1) (d + 1) = 0 := by
        simp [extStirlingSecond, show ¬ (0 : ℤ) ≤ d + 1 by omega,
          show ¬ ((m : ℤ) + 1) < 0 by omega]
      have h2 : extStirlingSecond m (d + 1) = 0 := by
        simp [extStirlingSecond, show ¬ (0 : ℤ) ≤ d + 1 by omega]
      have h3 : extStirlingSecond m d = 0 := by
        simp [extStirlingSecond, show ¬ (0 : ℤ) ≤ d by omega]
      rw [Nat.cast_succ, h1, h2, h3]
      simp

/-- **Total number of nonattacking anassas on the square board.** For natural numbers $m$ and
$k$ and each $p$, let $A_S(m, k, p)$ be the number of nonattacking placements of $k$ anassas on
the square board $[1, m]^2$ with exactly $p$ of them strictly below the main diagonal, that is,
the number of $k$-element sets of squares $(i, j) \in [1, m]^2$ in which no two squares have
the same $i$ or the same $i - j$ and exactly $p$ squares satisfy $j < i$. Then, in $\mathbb{Q}$,
$$
\sum_{p=0}^{k} A_S(m, k, p) = \sum_{j=0}^{\lceil k/2 \rceil} (m-k+j)_j
\left\{ {m \atop m-k+j} \right\} 2^{k-2j} \left( \binom{k-j}{j-1} + \binom{k-j+1}{j} \right),
$$
where $(x)_j = x(x-1) \cdots (x-j+1)$ is the falling factorial, $\binom{k-j}{-1} = 0$, the power
$2^{k-2j}$ has an integer exponent, and $\left\{ {n \atop i} \right\}$ is Knuth's extension of
the Stirling numbers of the second kind to integer arguments; since $m \ge 0$, here it is the
ordinary Stirling number when $m - k + j \ge 0$ and $0$ otherwise.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 13 (`jis-2025-25.8.6-thm-13`). -/
public theorem sum_anassasBelow_eq (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ j ∈ range ((k + 1) / 2 + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * extStirlingSecond m ((m : ℤ) - k + j) *
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) := by
  let F (j : ℕ) : ℚ :=
    (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * extStirlingSecond m ((m : ℤ) - k + j)
  have h1 :
      (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ p ∈ range (k + 1), ∑ j ∈ range (p + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * Ring.choose ((k : ℚ) - p - 1) j *
          ((k - j).choose (k - p) : ℚ) *
          (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ) := by
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    have hZ := anassasBelow_eq_sum m k p (by omega)
    have hQ : ((anassasBelow m k p : ℤ) : ℚ) =
        ∑ j ∈ range (p + 1),
          (((∏ t ∈ range j, ((m : ℤ) - k + j - t)) * Ring.choose ((k : ℤ) - p - 1) j *
            ((k - j).choose (k - p) : ℤ) *
            extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1)) : ℚ) := by
      exact_mod_cast hZ
    simpa only [Int.cast_natCast] using hQ.trans (by
      refine sum_congr rfl fun j _ => ?_
      have hch : ((Ring.choose ((k : ℤ) - p - 1) j : ℤ) : ℚ) = Ring.choose ((k : ℚ) - p - 1) j := by
        simpa using Ring.map_choose (Int.castRingHom ℚ) ((k : ℤ) - p - 1) j
      push_cast
      rw [hch])
  rw [h1]
  have hswap :
      (∑ p ∈ range (k + 1), ∑ j ∈ range (p + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * Ring.choose ((k : ℚ) - p - 1) j *
          ((k - j).choose (k - p) : ℚ) *
          (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ)) =
      ∑ j ∈ range (k + 1),
        anassaInner (k - j) j *
          ((∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
            (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ)) := by
    have hreidx :
        (∑ p ∈ range (k + 1), ∑ j ∈ range (p + 1),
          (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * Ring.choose ((k : ℚ) - p - 1) j *
            ((k - j).choose (k - p) : ℚ) *
            (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ)) =
        ∑ j ∈ range (k + 1), ∑ r ∈ range (k - j + 1),
          (Ring.choose ((r : ℚ) - 1) j * ((k - j).choose r : ℚ)) *
            ((∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
              (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ)) := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun a => ⟨a.2, k - a.1⟩) (fun b => ⟨k - b.2, b.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨p, j⟩ h
        simp only [mem_sigma, mem_range] at h ⊢
        omega
      · rintro ⟨j, r⟩ h
        simp only [mem_sigma, mem_range] at h ⊢
        omega
      · rintro ⟨p, j⟩ h
        simp only [mem_sigma, mem_range] at h
        exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
      · rintro ⟨j, r⟩ h
        simp only [mem_sigma, mem_range] at h
        exact Sigma.ext (by dsimp) (heq_of_eq (by dsimp; omega))
      · rintro ⟨p, j⟩ h
        simp only [mem_sigma, mem_range] at h
        have hcast : ((k - p : ℕ) : ℚ) = (k : ℚ) - (p : ℚ) := Nat.cast_sub (by omega)
        rw [hcast]
        ring
    rw [hreidx]
    refine sum_congr rfl fun j _ => ?_
    rw [anassaInner, sum_mul]
  rw [hswap]
  have hFstep : ∀ j : ℕ,
      (∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
        (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ) =
      F (j + 1) + F j := by
    intro j
    rw [extStirlingSecond_step_rat m ((m : ℤ) - k + j)]
    have hprod :
        (∏ t ∈ range (j + 1), ((m : ℚ) - k + ((j + 1 : ℕ) : ℚ) - t)) =
        ((m : ℚ) - k + j + 1) * ∏ t ∈ range j, ((m : ℚ) - k + j - t) := by
      rw [prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      · ring
      · refine prod_congr rfl fun t _ => by ring
    dsimp [F]
    rw [hprod]
    push_cast
    rw [show (m : ℤ) - k + ((j : ℤ) + 1) = (m : ℤ) - k + j + 1 by omega]
    ring
  have hsplit :
      (∑ j ∈ range (k + 1),
        anassaInner (k - j) j *
          ((∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
            (extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) : ℚ))) =
      ∑ j ∈ range (k + 1),
        (anassaInner (k - j) j +
          (if j = 0 then 0 else anassaInner (k - j + 1) (j - 1))) * F j := by
    simp_rw [hFstep, mul_add, sum_add_distrib]
    have hshift :
        (∑ j ∈ range (k + 1), anassaInner (k - j) j * F (j + 1)) =
        ∑ j ∈ range (k + 1),
          (if j = 0 then 0 else anassaInner (k - j + 1) (j - 1)) * F j := by
      rw [sum_range_succ' (fun j =>
        (if j = 0 then 0 else anassaInner (k - j + 1) (j - 1)) * F j) k,
        sum_range_succ (fun j => anassaInner (k - j) j * F (j + 1)) k]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have hFk1 : F (k + 1) = 0 := by
        dsimp [F]
        have hz : extStirlingSecond m ((m : ℤ) - k + ((k : ℤ) + 1)) = 0 := by
          rw [show (m : ℤ) - k + ((k : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega,
            extStirlingSecond_natCast]
          exact Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)
        rw [Nat.cast_succ, hz, Nat.cast_zero, mul_zero]
      rw [hFk1, mul_zero, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show k - (j + 1) + 1 = k - j by omega]
    rw [hshift, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hcoeff :
      (∑ j ∈ range (k + 1),
        (anassaInner (k - j) j +
          (if j = 0 then 0 else anassaInner (k - j + 1) (j - 1))) * F j) =
      ∑ j ∈ range (k + 1), anassaCoeff k j * F j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [anassaInner_sum_eq_anassaCoeff k j (by omega)]
  rw [hcoeff]
  have hcut :
      (∑ j ∈ range (k + 1), anassaCoeff k j * F j) =
      ∑ j ∈ range ((k + 1) / 2 + 1), anassaCoeff k j * F j := by
    symm
    refine sum_subset (range_mono (by omega : (k + 1) / 2 + 1 ≤ k + 1)) fun j hj1 hj => ?_
    rw [mem_range] at hj1
    rw [mem_range, not_lt] at hj
    rw [anassaCoeff_eq_zero_of_gt k j (by omega) (by omega), zero_mul]
  rw [hcut]
  refine sum_congr rfl fun j _ => ?_
  dsimp [F, anassaCoeff]
  ring

private theorem prod_fall_eq_factorial_mul_choose_rat (x : ℚ) (j : ℕ) :
    (∏ t ∈ range j, (x + j - t)) = (j.factorial : ℚ) * Ring.choose (x + j) j := by
  have hpoch : ∀ (r : ℚ) (n : ℕ),
      (n.factorial : ℚ) * Ring.choose r n = ∏ t ∈ range n, (r - (t : ℚ)) := by
    intro r n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ]
      calc
        ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) * Ring.choose r (n + 1)
          = (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * Ring.choose r (n + 1)) := by ring
        _ = (n.factorial : ℚ) * ((r - (n : ℚ)) * Ring.choose r n) := by
            rw [ring_choose_step]
        _ = (∏ t ∈ range n, (r - (t : ℚ))) * (r - (n : ℚ)) := by
            rw [← ihn]; ring
  exact (hpoch (x + j) j).symm

private theorem extStirlingSecond_anassa_eq_sum_associated_rat (m k j : ℕ) (hj : j ≤ k) :
    (extStirlingSecond m ((m : ℤ) - k + j) : ℚ) =
      ∑ p ∈ range (k - j + 1),
        (twoAssocStirlingSecond (p + k - j) p : ℚ) * Ring.choose (m : ℚ) (p + k - j) := by
  by_cases hkj : k - j ≤ m
  · have h1 : (m : ℤ) - k + j = ((m - (k - j) : ℕ) : ℤ) := by omega
    rw [h1, extStirlingSecond_natCast]
    have hward := stirlingSecond_sub_eq_sum_associated m (k - j) hkj
    have hQ : ((Nat.stirlingSecond m (m - (k - j)) : ℤ) : ℚ) =
        ∑ p ∈ range (k - j + 1),
          (((twoAssocStirlingSecond (k - j + p) p * (m.choose (k - j + p) : ℤ)) : ℚ)) := by
      exact_mod_cast hward
    simpa only [Int.cast_natCast] using hQ.trans (by
      refine sum_congr rfl fun p _ => ?_
      rw [Ring.choose_natCast, show k - j + p = p + k - j by omega]
      push_cast
      ring)
  · have hz : extStirlingSecond m ((m : ℤ) - k + j) = 0 := by
      simp [extStirlingSecond, show ¬ (0 : ℤ) ≤ (m : ℤ) - k + j by omega]
    rw [hz, Nat.cast_zero]
    symm
    refine sum_eq_zero fun p _ => ?_
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : m < p + k - j),
      Nat.cast_zero, mul_zero]

private theorem anassa_choose_mul_choose_eq_sum (m k j p : ℕ) (hj : j ≤ k) :
    Ring.choose ((m : ℚ) - k + j) j * Ring.choose (m : ℚ) (p + k - j) =
      ∑ i ∈ range (p + k + 1),
        (∑ b ∈ range (j + 1),
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)) *
          Ring.choose (m : ℚ) i := by
  symm
  calc
    (∑ i ∈ range (p + k + 1),
        (∑ b ∈ range (j + 1),
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)) *
          Ring.choose (m : ℚ) i)
      = ∑ b ∈ range (j + 1), (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
          ∑ i ∈ range (p + k + 1),
            Ring.choose (b : ℚ) (k + p - i) * Ring.choose (m : ℚ) i := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Ring.choose_natCast b]
        ring
    _ = ∑ b ∈ range (j + 1),
          Ring.choose (((p + k - j : ℕ) : ℚ) + j - k) b * Ring.choose (k : ℚ) (j - b) *
            Ring.choose (((m : ℚ) - k) + k + b) ((p + k - j) + j) := by
        refine sum_congr rfl fun b _ => ?_
        have hcv :
            (∑ i ∈ range (p + k + 1),
              Ring.choose (b : ℚ) (k + p - i) * Ring.choose (m : ℚ) i) =
            Ring.choose ((b : ℚ) + m) (p + k) := by
          rw [ring_choose_add_symm]
          refine sum_congr rfl fun i _ => ?_
          rw [add_comm k p]
        rw [hcv, Ring.choose_natCast]
        have hp1 : ((p + k - j : ℕ) : ℚ) + j - k = (p : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
          ring
        have hp2 : (p + k - j) + j = p + k := by omega
        rw [hp1, hp2, Ring.choose_natCast, show ((m : ℚ) - k) + k + b = (b : ℚ) + m by ring]
    _ = Ring.choose ((m : ℚ) - k + j) j * Ring.choose (m : ℚ) (p + k - j) := by
        rw [sum_choose_choose_choose_eq]
        rw [sub_add_cancel, mul_comm]

/-- **Polynomial formula for the number of nonattacking anassas.** For natural numbers $m$ and
$k$, let $A_S(m, k, p)$ be the number of nonattacking placements of $k$ anassas on the square
board $[1, m]^2$ with exactly $p$ of them strictly below the main diagonal, that is, the number
of $k$-element sets of squares $(i, j) \in [1, m]^2$ in which no two squares have the same $i$
or the same $i - j$ and exactly $p$ squares satisfy $j < i$. Then, in $\mathbb{Q}$,
$\sum_{p=0}^{k} A_S(m, k, p) = \sum_{d=0}^{2k} c_d m^d$ with
$$
c_d = \sum_{i=d}^{2k} \frac{(-1)^{i-d}}{i!} \left[ {i \atop d} \right]
\sum_{j=0}^{U(i,k)} \alpha(k, j) \sum_{p=L(i,k)}^{k-j} S_2(p+k-j, p)
\sum_{b=0}^{j} \binom{p}{b} \binom{k}{j-b} \binom{b}{k+p-i},
$$
where $\left[ {i \atop d} \right]$ is the unsigned Stirling number of the first kind, $S_2$ is
the 2-associated Stirling number of the second kind,
$\alpha(k, j) = 2^{k-2j} \left( \binom{k-j}{j-1} + \binom{k-j+1}{j} \right) j!$ with
$\binom{k-j}{-1} = 0$ and an integer exponent in $2^{k-2j}$,
$U(i, k) = \min(\lceil k/2 \rceil, 2k - i)$ and $L(i, k) = \max(0, i - k)$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 16 (`jis-2025-25.8.6-thm-16`). -/
public theorem sum_anassasBelow_eq_poly (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ d ∈ range (2 * k + 1),
        (∑ i ∈ Icc d (2 * k), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
              ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
              (j.factorial : ℚ) *
              ∑ p ∈ Icc (i - k) (k - j), (twoAssocStirlingSecond (p + k - j) p : ℚ) *
                ∑ b ∈ range (j + 1),
                  (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)) *
          (m : ℚ) ^ d := by
  rw [sum_anassasBelow_eq]
  let α (j : ℕ) : ℚ :=
    (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
      ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
      (j.factorial : ℚ)
  let B (j p i : ℕ) : ℚ :=
    ∑ b ∈ range (j + 1),
      (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)
  have h1 :
      (∑ j ∈ range ((k + 1) / 2 + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * extStirlingSecond m ((m : ℤ) - k + j) *
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))) =
      ∑ j ∈ range ((k + 1) / 2 + 1), ∑ p ∈ range (k - j + 1), ∑ i ∈ range (p + k + 1),
        α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i * Ring.choose (m : ℚ) i := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hjk : j ≤ k := by omega
    rw [prod_fall_eq_factorial_mul_choose_rat ((m : ℚ) - k) j,
      extStirlingSecond_anassa_eq_sum_associated_rat m k j hjk]
    calc
      (j.factorial : ℚ) * Ring.choose ((m : ℚ) - k + j) j *
          (∑ p ∈ range (k - j + 1),
            (twoAssocStirlingSecond (p + k - j) p : ℚ) * Ring.choose (m : ℚ) (p + k - j)) *
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))
        = ∑ p ∈ range (k - j + 1),
            α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
              (Ring.choose ((m : ℚ) - k + j) j * Ring.choose (m : ℚ) (p + k - j)) := by
          rw [mul_sum, sum_mul, sum_mul]
          refine sum_congr rfl fun p _ => ?_
          dsimp [α]
          ring
      _ = ∑ p ∈ range (k - j + 1), ∑ i ∈ range (p + k + 1),
            α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i * Ring.choose (m : ℚ) i := by
          refine sum_congr rfl fun p _ => ?_
          rw [anassa_choose_mul_choose_eq_sum m k j p hjk, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          dsimp [B]
          ring
  rw [h1]
  have hreidx :
      (∑ j ∈ range ((k + 1) / 2 + 1), ∑ p ∈ range (k - j + 1), ∑ i ∈ range (p + k + 1),
        α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i * Ring.choose (m : ℚ) i) =
      ∑ i ∈ range (2 * k + 1),
        (∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
          α j * ∑ p ∈ Icc (i - k) (k - j),
            (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i) *
          Ring.choose (m : ℚ) i := by
    have htri :
        (∑ j ∈ range ((k + 1) / 2 + 1), ∑ p ∈ range (k - j + 1), ∑ i ∈ range (p + k + 1),
          α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i * Ring.choose (m : ℚ) i) =
        ∑ i ∈ range (2 * k + 1),
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            ∑ p ∈ Icc (i - k) (k - j),
              α j * (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i *
                Ring.choose (m : ℚ) i := by
      simp_rw [sum_sigma']
      refine sum_nbij'
        (fun a => ⟨a.2.2, ⟨a.1, a.2.1⟩⟩)
        (fun b => ⟨b.2.1, ⟨b.2.2, b.1⟩⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨j, ⟨p, i⟩⟩ h
        simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
        omega
      · rintro ⟨i, ⟨j, p⟩⟩ h
        simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
        omega
      · rintro ⟨j, ⟨p, i⟩⟩ _; rfl
      · rintro ⟨i, ⟨j, p⟩⟩ _; rfl
    rw [htri]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => by ring
  rw [hreidx]
  -- Expand `Ring.choose (m : ℚ) i` in powers of `m` and swap `i` and `d`.
  have hexp :
      (∑ i ∈ range (2 * k + 1),
        (∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
          α j * ∑ p ∈ Icc (i - k) (k - j),
            (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i) *
          Ring.choose (m : ℚ) i) =
      ∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        ((-1 : ℚ) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            α j * ∑ p ∈ Icc (i - k) (k - j),
              (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i) *
          (m : ℚ) ^ d := by
    refine sum_congr rfl fun i _ => ?_
    rw [ring_choose_eq_sum_stirlingFirst i (m : ℚ), mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [hexp]
  have hswap :
      (∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        ((-1 : ℚ) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            α j * ∑ p ∈ Icc (i - k) (k - j),
              (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i) *
          (m : ℚ) ^ d) =
      ∑ d ∈ range (2 * k + 1), ∑ i ∈ Icc d (2 * k),
        ((-1 : ℚ) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            α j * ∑ p ∈ Icc (i - k) (k - j),
              (twoAssocStirlingSecond (p + k - j) p : ℚ) * B j p i) *
          (m : ℚ) ^ d := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun a => ⟨a.2, a.1⟩) (fun b => ⟨b.2, b.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i, d⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · rintro ⟨d, i⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · rintro ⟨i, d⟩ _; rfl
    · rintro ⟨d, i⟩ _; rfl
  rw [hswap]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]

end

end MetaMathlibExt
