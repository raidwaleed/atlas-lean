/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weak majorization and nondecreasing convex functions

On a finite sample, the largest slope of a chord from the left, or zero if there is no
such chord, gives a supporting line at each sample point. Along a nonincreasing list these
slopes are nonnegative and nonincreasing, so Abel's inequality applies to the prefix bounds.
-/

open Finset

namespace MathlibExt

private theorem sum_le_of_prefix {n : ℕ} {J : Set ℝ} {g : ℝ → ℝ} {x y : Fin n → ℝ}
    (hn : 1 ≤ n) (hg : ConvexOn ℝ J g) (hm : MonotoneOn g J)
    (hmem : ∀ i, x i ∈ J ∧ y i ∈ J) (hx : Antitone x)
    (hp : ∀ k ≤ n, (∑ i : Fin n with i.val < k, x i) ≤ ∑ i : Fin n with i.val < k, y i) :
    (∑ i, g (x i)) ≤ ∑ i, g (y i) := by
  let t := univ.image x ∪ univ.image y
  have hxt (i) : x i ∈ t := mem_union_left _ (mem_image_of_mem x (mem_univ i))
  have hyt (i) : y i ∈ t := mem_union_right _ (mem_image_of_mem y (mem_univ i))
  have ht : t.Nonempty := ⟨_, hxt ⟨0, hn⟩⟩
  have htJ : ∀ u ∈ t, u ∈ J := by
    intro u hu
    rcases mem_union.mp hu with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.mp h
    · exact (hmem i).1
    · exact (hmem i).2
  let chord (u v : ℝ) := if v < u then (g u - g v) / (u - v) else 0
  let D (u : ℝ) := t.sup' ht (chord u)
  have hD {u : ℝ} (hu : u ∈ t) : 0 ≤ D u := by
    simpa only [chord, ite_eq_right (lt_irrefl u)] using le_sup' (chord u) hu
  have between {u v : ℝ} (hu : u ∈ t) (hv : v ∈ t) (huv : u < v) :
      D u ≤ (g v - g u) / (v - u) ∧ (g v - g u) / (v - u) ≤ D v := by
    constructor
    · refine sup'_le ht _ fun a ha => ?_
      by_cases hau : a < u
      · simpa only [chord, ite_eq_left hau] using
          hg.slope_mono_adjacent (htJ a ha) (htJ v hv) hau huv
      · simp only [chord, ite_eq_right hau]
        exact div_nonneg (sub_nonneg.mpr (hm (htJ u hu) (htJ v hv) huv.le))
          (sub_nonneg.mpr huv.le)
    · simpa only [chord, ite_eq_left huv] using le_sup' (chord v) hu
  have support (i : Fin n) : (y i - x i) * D (x i) ≤ g (y i) - g (x i) := by
    rw [mul_comm]
    rcases lt_trichotomy (x i) (y i) with h | h | h
    · exact (le_div_iff₀ (sub_pos.mpr h)).mp (between (hxt i) (hyt i) h).1
    · simp [h]
    · have h' := (div_le_iff₀ (sub_pos.mpr h)).mp (between (hyt i) (hxt i) h).2
      simpa only [← mul_neg, neg_sub] using neg_le_neg h'
  -- Extend by zero to apply Abel's inequality to sums over natural number ranges.
  let ext (a : Fin n → ℝ) (i : ℕ) := if h : i < n then a ⟨i, h⟩ else 0
  have hprefix (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
      (∑ i : Fin n with i.val < k, a i) = ∑ i ∈ range k, ext a i := by
    refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.val_injective h) ?_ (fun i _ => by simp [ext, i.isLt])
    intro i hi
    have h := mem_range.mp hi
    exact ⟨⟨i, h.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  let w := ext (fun i => D (x i))
  have hw : 0 ≤ w := by
    intro i
    by_cases hi : i < n
    · simpa [w, ext, hi] using hD (hxt ⟨i, hi⟩)
    · simp [w, ext, hi]
  have ha : AntitoneOn w (Set.Iio n) := by
    intro i hi j hj hij
    change i < n at hi
    change j < n at hj
    simp only [w, ext, hi, hj, dite_true]
    rcases (hx (Fin.mk_le_mk.mpr hij : (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩)).eq_or_lt with h | h
    · exact le_of_eq (congrArg D h)
    · exact (between (hxt _) (hxt _) h).elim le_trans
  have hweighted := sum_mul_le_sum_mul_of_sum_range_le (n := n) (f := ext x) (c := ext y)
    (fun k hk => by rw [← hprefix x k hk, ← hprefix y k hk]; exact hp k hk) hw ha
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hweighted
  simp only [w, ext, Fin.isLt, dite_true, Fin.eta] at hweighted
  have hsum := sum_le_sum (s := univ) fun i _ => support i
  simp only [sub_mul, sum_sub_distrib] at hsum
  exact sub_nonneg.mp ((sub_nonneg.mpr hweighted).trans hsum)

/-- **Weak majorization and nondecreasing convex functions.** Let `n ≥ 1` and let `g` be convex
and nondecreasing on an interval `J` with no greatest element. If `J` has a least element,
suppose `g` has a finite right derivative there. For two nonincreasing lists `x, y` in `J`,
if every prefix sum of `x` is at most the corresponding prefix sum of `y`, then the same
inequality holds for the sums of `g` over the two lists. The totals of `x` and `y` need not agree.

The finite chord argument needs neither endpoint condition nor the ordering of `y`: it uses
only supporting lines on the sample and the order of their slopes along `x`. The prefix of
length zero contributes the automatic comparison `0 ≤ 0`. -/
public theorem weak_prefix_convex_sum_le (n : ℕ) (J : Set ℝ) (g : ℝ → ℝ) (x y : Fin n → ℝ)
    (hn : 1 ≤ n) (hg : ConvexOn ℝ J g) (hm : MonotoneOn g J)
    (_hright : ∀ a ∈ J, ∃ b ∈ J, a < b)
    (_hleft : ∀ a, IsLeast J a → DifferentiableWithinAt ℝ g (Set.Ioi a) a)
    (hmem : ∀ i, x i ∈ J ∧ y i ∈ J) (hx : Antitone x) (_hy : Antitone y)
    (hp : ∀ k ≤ n, (∑ i : Fin n with i.val < k, x i) ≤ ∑ i : Fin n with i.val < k, y i) :
    (∑ i, g (x i)) ≤ ∑ i, g (y i) :=
  sum_le_of_prefix hn hg hm hmem hx hp

end MathlibExt
