/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation of a finite jet along a segment

To double the bound on a normalized jet, move a distance controlled by the largest
successive weight ratio so far. Work downwards in the derivative order on each such
interval, starting with the bound at the highest order. This uses only a finite jet
and does not require differentiating a supremum of norms.
-/

open Filter Topology Set

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W s : ℕ → ℝ} {f : ℕ → ℝ → E} {B : ℝ}

private lemma jet_step (hW : ∀ j, 0 < W j) (hB : 0 ≤ B) {n : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hr : ∀ j ≤ n, W (j + 1) * (y - x) ≤ W j / 2)
    (hd : ∀ j ≤ n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t)
    (hi : ∀ j ≤ n, ‖f j x‖ ≤ B * (1 / 2 : ℝ) ^ (n + 1) * W j)
    (ht : ∀ t ∈ Icc x y, ‖f (n + 1) t‖ ≤ B * (1 / 2 : ℝ) ^ (n + 1) * W (n + 1)) :
    ∀ j ≤ n, ‖f j y‖ ≤ B * (1 / 2 : ℝ) ^ n * W j := by
  let C := B * (1 / 2 : ℝ) ^ n
  have hC : 0 ≤ C := by unfold C; positivity
  have he : B * (1 / 2 : ℝ) ^ (n + 1) = C / 2 := by unfold C; rw [pow_succ]; ring
  rw [he] at hi ht
  intro j hj
  suffices ∀ t ∈ Icc x y, ‖f j t‖ ≤ C * W j from this y (right_mem_Icc.mpr hxy)
  refine Nat.decreasingInduction' (motive := fun k ↦ ∀ t ∈ Icc x y, ‖f k t‖ ≤ C * W k)
    ?_ (Nat.le_succ_of_le hj) ?_
  · intro k hk _ ih t htx
    have hk' : k ≤ n := Nat.le_of_lt_succ hk
    have hv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hd k hk' u (Icc_subset_Icc hx hy hu)).hasDerivWithinAt)
      (fun u hu ↦ ih u (Ico_subset_Icc_self hu)) t htx
    have hle := hv.trans (mul_le_mul_of_nonneg_left (sub_le_sub htx.2 (le_refl x))
      (mul_nonneg hC (hW _).le))
    have hnorm := norm_le_norm_add_norm_sub (f k x) (f k t)
    rw [norm_sub_rev] at hnorm
    change ‖f k t‖ ≤ C * W k
    linarith only [hnorm, hi k hk', hle, mul_le_mul_of_nonneg_left (hr k hk') hC]
  · intro t htx
    exact (ht t htx).trans (mul_le_mul_of_nonneg_right (by linarith) (hW _).le)

/-- Let `W` be positive and `s` nonnegative and nonsummable, with
`W (j+1) * s n ≤ W j / 2` for `j ≤ n`. For each `δ > 0` there is an order `N` such that
successive derivatives of orders `j ≤ N` bounded in norm by `B * 2^(-j) * W j` on `[0,1]`
and by `B * 2^(-N) * W j` at zero give a value of norm at most `B δ` at one, for `B ≥ 0`. -/
public theorem finite_jet_propagation (hW : ∀ j, 0 < W j) (hs : ∀ j, 0 ≤ s j)
    (hr : ∀ n, ∀ j ≤ n, W (j + 1) * s n ≤ W j / 2) (hdiv : ¬Summable s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (B : ℝ), 0 ≤ B → ∀ f : ℕ → ℝ → E,
      (∀ j < N, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t) →
      (∀ j ≤ N, ∀ t ∈ Icc (0 : ℝ) 1, ‖f j t‖ ≤ B * (1 / 2 : ℝ) ^ j * W j) →
      (∀ j ≤ N, ‖f j 0‖ ≤ B * (1 / 2 : ℝ) ^ N * W j) → ‖f 0 1‖ ≤ B * δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (hW 0))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let S := fun n : ℕ ↦ ∑ j ∈ Finset.range n, s j
  have htop : Tendsto S atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hs).mp hdiv
  obtain ⟨N, hN, hNk⟩ := ((htop.eventually (eventually_ge_atTop (S k + 1))).and
    (eventually_ge_atTop k)).exists
  refine ⟨N, ?_⟩
  intro B hB f hd hb hi
  let t := fun n ↦ min 1 (S N - S n)
  have ht (n : ℕ) (hn : n ≤ N) : t n ∈ Icc (0 : ℝ) 1 := by
    have he : S n ≤ S N := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun j _ _ ↦ hs j)
    exact ⟨le_min zero_le_one (sub_nonneg.mpr he), min_le_left _ _⟩
  have hh : ∀ j ≤ k, ‖f j (t k)‖ ≤ B * (1 / 2 : ℝ) ^ k * W j := by
    refine Nat.decreasingInduction' (motive := fun n ↦
      ∀ j ≤ n, ‖f j (t n)‖ ≤ B * (1 / 2 : ℝ) ^ n * W j) ?_ hNk ?_
    · intro n hn _ ih
      have he : S (n + 1) = S n + s n := Finset.sum_range_succ s n
      have hle : t (n + 1) ≤ t n := min_le_min_left _ (by linarith [hs n])
      have hstep : t n - t (n + 1) ≤ s n := by
        unfold t
        rw [he]
        rcases le_total 1 (S N - (S n + s n)) with h | h
        · rw [min_eq_left h]; linarith [min_le_left (1 : ℝ) (S N - S n), hs n]
        rw [min_eq_right h]; linarith [min_le_right (1 : ℝ) (S N - S n)]
      refine jet_step hW hB (ht _ hn).1 hle (ht _ hn.le).2 (fun j hj ↦ ?_)
        (fun j hj ↦ hd j (hj.trans_lt hn)) (fun j hj ↦ ih j (Nat.le_succ_of_le hj)) ?_
      · exact (mul_le_mul_of_nonneg_left hstep (hW _).le).trans (hr n j hj)
      exact fun u hu ↦ hb _ hn _ (Icc_subset_Icc (ht _ hn).1 (ht _ hn.le).2 hu)
    simpa [t] using hi
  have he : t k = 1 := min_eq_left (by linarith)
  rw [he] at hh
  refine (hh 0 (Nat.zero_le _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ (hW 0)).mp hk).le hB

end FractalUncertainty
