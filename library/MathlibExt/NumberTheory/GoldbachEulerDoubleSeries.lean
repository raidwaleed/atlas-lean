/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The double series of reciprocal powers in the Goldbach–Euler identity

The sum of $1/n^k$ over integer pairs $n,k \ge 2$ is $1$, both as a sum over pairs and
as an iterated sum over the exponent and then the base.
-/

/-- **Double series of reciprocal powers.** The real family $1/n^k$ indexed by all integer
pairs $n,k \ge 2$ has sum $1$, counting each pair separately. Summing over the exponent first
also gives

$$
\sum_{n=2}^{\infty}\sum_{k=2}^{\infty}\frac{1}{n^k}
= \sum_{n=2}^{\infty}\frac{1}{n(n-1)} = 1.
$$

Source: derived here. -/
public theorem Real.hasSum_reciprocal_powers :
    HasSum (fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)) 1 ∧
      (∑' n : ℕ, ∑' k : ℕ, 1 / ((n : ℝ) + 2) ^ (k + 2)) =
        ∑' n : ℕ, 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) ∧
      (∑' n : ℕ, 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) = 1 := by
  let f (p : ℕ × ℕ) : ℝ := 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)
  let g (n : ℕ) : ℝ := 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))
  have hrow (n : ℕ) : HasSum (fun k => f (n, k)) (g n) := by
    have hn : 1 < (n : ℝ) + 2 := lt_add_of_nonneg_of_lt (Nat.cast_nonneg n) one_lt_two
    have hr := inv_lt_one_of_one_lt₀ hn
    have heq : g n = (1 - ((n : ℝ) + 2)⁻¹)⁻¹ * ((n : ℝ) + 2)⁻¹ ^ 2 := by
      rw [← div_eq_inv_mul, eq_div_iff (sub_pos.mpr hr).ne']
      dsimp [g]
      field_simp
      ring
    rw [heq]
    refine ((hasSum_geometric_of_lt_one (by positivity) hr).mul_right _).congr_fun fun k => ?_
    dsimp [f]
    rw [one_div, ← inv_pow, pow_add]
  have hg : HasSum g 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => by dsimp [g]; positivity) _).2 ?_
    let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hstep (n : ℕ) : g n = u n - u (n + 1) := by
      simp only [g, u, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      field_simp
      ring
    simp_rw [hstep, Finset.sum_range_sub']
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hs : Summable f := by
    have hf : 0 ≤ f := fun p => by dsimp [f]; positivity
    exact (summable_prod_of_nonneg hf).2 ⟨fun n => (hrow n).summable,
      hg.summable.congr fun n => (hrow n).tsum_eq.symm⟩
  have heq : (∑' n, ∑' k, f (n, k)) = ∑' n, g n := tsum_congr fun n => (hrow n).tsum_eq
  exact ⟨hs.hasSum_iff.mpr (hs.tsum_prod.trans (heq.trans hg.tsum_eq)), heq, hg.tsum_eq⟩
