/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Marden's theorem

This file proves that the critical points of a cubic with three noncollinear complex roots are the
foci of the ellipse tangent to the three side lines of the root triangle at their midpoints.
-/

@[expose] public section

namespace MetaMathlibExt

/-- For all complex `z, w`, the quotient `z / w` has nonzero imaginary part exactly when the signed
area `z.im * w.re - z.re * w.im` is nonzero. -/
private lemma marden_im_div_ne_iff {z w : ℂ} :
    (z / w).im ≠ 0 ↔ z.im * w.re - z.re * w.im ≠ 0 := by
  rw [Complex.div_im, ← sub_div]
  by_cases hw : w = 0 <;> simp [hw]

/-- If `(b - a) / (c - a)` has nonzero imaginary part, then so has the quotient
`(c - b) / (a - b)` obtained from it by replacing `a, b, c` with `b, c, a`. -/
private lemma marden_cyclic_nondegenerate {a b c : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0) : ((c - b) / (a - b)).im ≠ 0 := by
  rw [marden_im_div_ne_iff] at h ⊢
  convert h using 1
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma marden_critical_points (a b c : ℂ) :
    ∃ f1 f2 : ℂ,
      Polynomial.roots (Polynomial.derivative
        ((Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c))) = {f1, f2} ∧
      f1 + f2 = 2 * (a + b + c) / 3 ∧
      f1 * f2 = (a * b + b * c + c * a) / 3 := by
  let p := Polynomial.derivative
    ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c))
  have hp : p = Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.C (-(2 * (a + b + c))) * Polynomial.X +
      Polynomial.C (a * b + b * c + c * a) := by
    simp only [p, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_neg, map_mul, map_add, map_ofNat]
    ring
  have hdegree : p.natDegree = 2 := by
    rw [hp]
    compute_degree <;> norm_num
  have hcard : p.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdegree]
  rcases Multiset.card_eq_two.mp hcard with ⟨f1, f2, hroots⟩
  have hvieta := (Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'
    (R := ℂ) (a := 3) (b := -(2 * (a + b + c)))
    (c := a * b + b * c + c * a) (x1 := f1) (x2 := f2) (by norm_num)).mp
    (hp ▸ hroots)
  refine ⟨f1, f2, hroots, ?_, hvieta.2⟩
  convert hvieta.1 using 1
  ring

private lemma marden_midpoint_data {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ((a + b) / 2 - f1) * ((a + b) / 2 - f2) = -(b - a) ^ 2 / 12 ∧
      ((a + b) / 2 - f1) + ((a + b) / 2 - f2) = (a + b - 2 * c) / 3 := by
  constructor
  · calc
      ((a + b) / 2 - f1) * ((a + b) / 2 - f2) =
          ((a + b) / 2) ^ 2 - (a + b) / 2 * (f1 + f2) + f1 * f2 := by ring
      _ = -(b - a) ^ 2 / 12 := by rw [hsum, hprod]; ring
  · rw [show ((a + b) / 2 - f1) + ((a + b) / 2 - f2) =
      a + b - (f1 + f2) by ring, hsum]
    ring

private lemma marden_distance_sum_sq (u v : ℂ) :
    (‖u‖ + ‖v‖) ^ 2 =
      (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) / 2 + 2 * ‖u * v‖ := by
  rw [parallelogram_law_with_norm ℂ, norm_mul]
  ring

/-- If `f1 + f2 = 2 (a + b + c) / 3` and `f1 f2 = (a b + b c + c a) / 3`, then the squared sum of
the distances from the midpoint of `a, b` to `f1` and `f2` is one ninth of the sum of the squared
side lengths of the triangle `a, b, c` plus half of `‖f2 - f1‖ ^ 2`. -/
private lemma marden_midpoint_sum_sq {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    (‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖) ^ 2 =
      (‖b - a‖ ^ 2 + ‖c - b‖ ^ 2 + ‖a - c‖ ^ 2) / 9 + ‖f2 - f1‖ ^ 2 / 2 := by
  have hmid := marden_midpoint_data hsum hprod
  have hside := parallelogram_law_with_norm ℂ (a - c) (b - c)
  rw [show a - c + (b - c) = a + b - 2 * c by ring, sub_sub_sub_cancel_right,
    norm_sub_rev a b, norm_sub_rev b c] at hside
  rw [marden_distance_sum_sq, hmid.2, sub_sub_sub_cancel_left, hmid.1]
  simp only [norm_div, norm_neg, norm_pow]
  norm_num
  linarith

/-- If `f1 + f2 = 2 (a + b + c) / 3` and `f1 f2 = (a b + b c + c a) / 3`, then the midpoints of
`a, b` and of `b, c` have the same sum of distances to `f1` and `f2`. -/
private lemma marden_midpoint_sums {a b c f1 f2 : ℂ}
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ =
      ‖(b + c) / 2 - f1‖ + ‖(b + c) / 2 - f2‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [marden_midpoint_sum_sq hsum hprod,
    marden_midpoint_sum_sq (c := a) (by rw [hsum]; ring) (by rw [hprod]; ring)]
  ring

private lemma marden_side_sum_im_ne {a b c : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0) :
    (((a + b - 2 * c) / 3) / (b - a)).im ≠ 0 := by
  rw [marden_im_div_ne_iff] at h ⊢
  convert mul_ne_zero (by norm_num : (2 / 3 : ℝ) ≠ 0) h using 1
  simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  norm_num
  ring

/-- If `u v = -1 / 12`, the imaginary part of `u + v` is nonzero and `t` is a nonzero real number,
then `‖u‖ + ‖v‖ < ‖u + t‖ + ‖v + t‖`. -/
private lemma marden_normalized_strict {u v : ℂ}
    (huv : u * v = -(1 : ℂ) / 12) (him : (u + v).im ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ‖u‖ + ‖v‖ < ‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖ := by
  have hu : u ≠ 0 := by
    rintro rfl
    norm_num at huv
  obtain ⟨k, hk, hv⟩ : ∃ k : ℝ, 0 < k ∧ v = -((k : ℂ) * (starRingEnd ℂ) u) := by
    have hnormSq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨1 / (12 * Complex.normSq u), by positivity, mul_left_cancel₀ hu ?_⟩
    rw [huv, mul_neg, mul_left_comm, Complex.mul_conj]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hnormSq.ne']
  have hvt (s : ℝ) : ‖v + (s : ℂ)‖ = ‖(k : ℂ) * u - (s : ℂ)‖ := by
    rw [← Complex.norm_conj, ← norm_neg, hv]
    congr 1
    simp
    ring
  have huim : (1 + k) * u.im ≠ 0 := by
    convert him using 1
    simp [hv]
    ring
  have hray : ¬SameRay ℝ (u + (t : ℂ)) ((k : ℂ) * u - (t : ℂ)) := by
    rw [Complex.sameRay_iff_arg_div_eq_zero, Complex.arg_eq_zero_iff]
    refine fun h => marden_im_div_ne_iff.mpr ?_ h.2
    convert mul_ne_zero (neg_ne_zero.mpr ht) huim using 1
    simp
    ring
  calc
    ‖u‖ + ‖v‖ = (1 + k) * ‖u‖ := by
      have hv0 := hvt 0
      rw [Complex.ofReal_zero, add_zero, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hk.le] at hv0
      rw [hv0]
      ring
    _ = ‖(u + (t : ℂ)) + ((k : ℂ) * u - (t : ℂ))‖ := by
      rw [show (u + (t : ℂ)) + ((k : ℂ) * u - (t : ℂ)) = ((1 + k : ℝ) : ℂ) * u by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + k)]
    _ < ‖u + (t : ℂ)‖ + ‖(k : ℂ) * u - (t : ℂ)‖ := norm_add_lt_of_not_sameRay hray
    _ = ‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖ := by rw [hvt]

private lemma marden_strict_side {a b c f1 f2 : ℂ}
    (h : ((b - a) / (c - a)).im ≠ 0)
    (hsum : f1 + f2 = 2 * (a + b + c) / 3)
    (hprod : f1 * f2 = (a * b + b * c + c * a) / 3) :
    ∀ t : ℝ, t ≠ 0 →
      ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ <
        ‖(a + b) / 2 + (t : ℂ) * (b - a) - f1‖ +
          ‖(a + b) / 2 + (t : ℂ) * (b - a) - f2‖ := by
  intro t ht
  have hd : b - a ≠ 0 := by
    intro hd
    simp [hd] at h
  have hmid := marden_midpoint_data hsum hprod
  have huv : ((a + b) / 2 - f1) / (b - a) * (((a + b) / 2 - f2) / (b - a)) = -(1 : ℂ) / 12 := by
    rw [div_mul_div_comm, hmid.1]
    field_simp [hd]
  have him : (((a + b) / 2 - f1) / (b - a) + ((a + b) / 2 - f2) / (b - a)).im ≠ 0 := by
    rw [← add_div, hmid.2]
    exact marden_side_sum_im_ne h
  have hshift (f : ℂ) : ‖(a + b) / 2 + (t : ℂ) * (b - a) - f‖ =
      ‖((a + b) / 2 - f) / (b - a) + (t : ℂ)‖ * ‖b - a‖ := by
    rw [← norm_mul, add_mul, div_mul_cancel₀ _ hd, sub_add_eq_add_sub]
  have hscaled := mul_lt_mul_of_pos_right (marden_normalized_strict huv him ht)
    (norm_pos_iff.mpr hd)
  rwa [add_mul, add_mul, ← norm_mul, ← norm_mul, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd,
    ← hshift, ← hshift] at hscaled

/-- **Marden's theorem.** Let $a, b, c$ be complex numbers such that $(b - a)/(c - a)$ has
nonzero imaginary part, so that they are the vertices of a nondegenerate triangle, and let
$p(z) = (z - a)(z - b)(z - c)$. Then there are complex numbers $f_1, f_2$ and a real number $L$
such that the roots of $p'$, counted with multiplicity, are exactly $f_1$ and $f_2$, and such
that the function $\sigma(z) = |z - f_1| + |z - f_2|$ satisfies
$\sigma((a + b)/2) = \sigma((b + c)/2) = \sigma((c + a)/2) = L$ and, for every real $t \ne 0$,
$\sigma((a + b)/2 + t(b - a)) > L$, $\sigma((b + c)/2 + t(c - b)) > L$ and
$\sigma((c + a)/2 + t(a - c)) > L$.

Thus the ellipse $\sigma(z) = L$ with foci $f_1$ and $f_2$ (a circle when $f_1 = f_2$) passes
through the midpoints of the three sides and touches each side line only at its midpoint: it is
the Steiner inellipse, and its foci are the roots of $p'$.

Proof: The statement is Marden's theorem (M. Marden, *Geometry of Polynomials*, 2nd ed.,
Math. Surveys No. 3, AMS, 1966; D. Kalman, *An Elementary Proof of Marden's Theorem*,
Amer. Math. Monthly 115(4) (2008), 330-338, <https://doi.org/10.1080/00029890.2008.11920532>).
Following [Wikipedia, *Marden's theorem*](https://en.wikipedia.org/wiki/Marden%27s_theorem),
we use Vieta's relations, the midpoint identity for the derivative, and the ellipse reflection
property expressed by a strict triangle inequality.

Proves `Wanted` entry `marden`.

Source: https://en.wikipedia.org/wiki/Marden%27s_theorem.
-/
theorem marden : ∀ (a b c : ℂ),
    ((b - a) / (c - a)).im ≠ 0 →
    ∃ (f1 f2 : ℂ) (L : ℝ),
      Polynomial.roots (Polynomial.derivative
        ((Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c))) = {f1, f2} ∧
      ‖(a + b) / 2 - f1‖ + ‖(a + b) / 2 - f2‖ = L ∧
      ‖(b + c) / 2 - f1‖ + ‖(b + c) / 2 - f2‖ = L ∧
      ‖(c + a) / 2 - f1‖ + ‖(c + a) / 2 - f2‖ = L ∧
      (∀ t : ℝ, t ≠ 0 →
        L < ‖(a + b) / 2 + (t : ℂ) * (b - a) - f1‖ +
          ‖(a + b) / 2 + (t : ℂ) * (b - a) - f2‖) ∧
      (∀ t : ℝ, t ≠ 0 →
        L < ‖(b + c) / 2 + (t : ℂ) * (c - b) - f1‖ +
          ‖(b + c) / 2 + (t : ℂ) * (c - b) - f2‖) ∧
      (∀ t : ℝ, t ≠ 0 →
        L < ‖(c + a) / 2 + (t : ℂ) * (a - c) - f1‖ +
          ‖(c + a) / 2 + (t : ℂ) * (a - c) - f2‖) := by
  intro a b c h
  rcases marden_critical_points a b c with ⟨f1, f2, hroots, hsum, hprod⟩
  have hbc := marden_cyclic_nondegenerate h
  have hsum_bc : f1 + f2 = 2 * (b + c + a) / 3 := by rw [hsum]; ring
  have hprod_bc : f1 * f2 = (b * c + c * a + a * b) / 3 := by rw [hprod]; ring
  have hsum_ca : f1 + f2 = 2 * (c + a + b) / 3 := by rw [hsum]; ring
  have hprod_ca : f1 * f2 = (c * a + a * b + b * c) / 3 := by rw [hprod]; ring
  have hmid_bc := marden_midpoint_sums hsum hprod
  have hmid_ca := hmid_bc.trans (marden_midpoint_sums hsum_bc hprod_bc)
  refine ⟨f1, f2, _, hroots, rfl, hmid_bc.symm, hmid_ca.symm,
    marden_strict_side h hsum hprod, ?_, ?_⟩
  · simpa only [hmid_bc] using marden_strict_side hbc hsum_bc hprod_bc
  · simpa only [hmid_ca] using
      marden_strict_side (marden_cyclic_nondegenerate hbc) hsum_ca hprod_ca

end MetaMathlibExt
