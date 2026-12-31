/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open scoped BigOperators
open Filter Finset Topology

/-- For real `r` with `|r| < 1`, the series `∑ (n + 1) rⁿ` over `n ≥ 0` has sum `1 / (1 - r)²`. -/
private theorem hasSum_succ_mul_geometric {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hr

/-- Let `A` and `X` be real numbers with `0 ≤ A` and `0 ≤ X ≤ 1`, and let `A < 1` if `X = 1`. Then
the series `∑ (i + 1) (A X^(i + 1))ⁱ` over `i ≥ 0` is summable. -/
private theorem supergeom_summable {A X : ℝ} (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hAX : X = 1 → A < 1) : Summable fun i : ℕ => ((i : ℝ) + 1) * (A * X ^ (i + 1)) ^ i := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ i : ℕ in atTop, A * X ^ (i + 1) ≤ r := by
    rcases hX1.eq_or_lt with rfl | hX
    · exact ⟨A, hA, hAX rfl, by simp⟩
    · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hX0 hX).comp
        (tendsto_add_atTop_nat 1)).const_mul A
      rw [mul_zero] at h
      exact ⟨1 / 2, by norm_num, by norm_num, h.eventually_le_const (by norm_num)⟩
  refine .of_norm_bounded_eventually_nat
    (hasSum_succ_mul_geometric (by rwa [Real.norm_of_nonneg hr0])).summable ?_
  filter_upwards [hr] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Let `m`, `ν` and `x` be real numbers with `|x| ≤ 1` and `|ν| < 1`, and let `|m ν| < 1` if
`|x| = 1`. Then, for all real `u`, `v` and `w`, the double series
`∑ (u + i v + j w) ν^(i + j + 1) (m x^(i + j + 1))ⁱ` over `i, j ≥ 0` is summable. -/
private theorem double_summable {m nu x : ℝ} (hx : |x| ≤ 1) (hnu : |nu| < 1)
    (hboundary : |x| = 1 → |m * nu| < 1) (u v w : ℝ) :
    Summable fun p : ℕ × ℕ => (u + p.1 * v + p.2 * w) *
      (nu ^ (p.1 + p.2 + 1) * (m * x ^ (p.1 + p.2 + 1)) ^ p.1) := by
  have h := ((supergeom_summable (abs_nonneg (m * nu)) (abs_nonneg x) hx hboundary).mul_of_nonneg
    (hasSum_succ_mul_geometric (r := |nu|) (by rwa [norm_abs_eq_norm])).summable
    (fun i => by positivity) fun j => by positivity).mul_left ((|u| + |v| + |w|) * |nu|)
  refine .of_norm_bounded h fun ⟨i, j⟩ => ?_
  have h1 : |u + i * v + j * w| ≤ (|u| + |v| + |w|) * ((i + 1) * (j + 1)) := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have : 0 ≤ |u| * (i * j + i + j) + |v| * (i * j + j + 1) + |w| * (i * j + i + 1) := by
      positivity
    linarith
  have h2 : |x| ^ (i * j) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  calc ‖_‖ = |u + i * v + j * w| * (|nu| * (|m * nu| * |x| ^ (i + 1)) ^ i * |nu| ^ j) *
        |x| ^ (i * j) := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
        ring
    _ ≤ (|u| + |v| + |w|) * ((i + 1) * (j + 1)) *
        (|nu| * (|m * nu| * |x| ^ (i + 1)) ^ i * |nu| ^ j) * 1 := by gcongr
    _ = _ := by ring

/-- Let `f k i` be real numbers for `k, i ≥ 0`. If the double series `∑ f (i + j + 1) i` over
`i, j ≥ 0` has sum `S`, then the series over `k ≥ 0` of the finite sums `∑_{i < k} f k i` also has
sum `S`. -/
private theorem hasSum_sum_range {f : ℕ → ℕ → ℝ} {S : ℝ}
    (h : HasSum (fun p : ℕ × ℕ => f (p.1 + p.2 + 1) p.1) S) :
    HasSum (fun k => ∑ i ∈ range k, f k i) S := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [sum_range_one, range_zero, sum_empty, sub_zero]
  refine ((HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma
    fun n => hasSum_fintype _).congr_fun fun n => ?_
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun i _ => f (n + 1) i, ← sum_coe_sort]
  refine sum_congr rfl fun ⟨p, hp⟩ _ => ?_
  obtain rfl := mem_antidiagonal.1 hp
  rfl

/-- Let the series `∑ f k` of real numbers be summable, and let `m` and `x` be real numbers with
`|x| ≤ 1`. Then the series `∑ f k / (1 - m xᵏ)` is summable, where `y / 0 = 0`. -/
private theorem summable_div_one_sub_mul_pow {f : ℕ → ℝ} (hf : Summable f) (m : ℝ) {x : ℝ}
    (hx : |x| ≤ 1) : Summable fun k => f k / (1 - m * x ^ k) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ k : ℕ, ‖(1 - m * x ^ k)⁻¹‖ ≤ C := by
    rcases hx.lt_or_eq with hx | hx
    · have h := (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx).const_mul m).const_sub 1).inv₀
        (by simp)
      obtain ⟨C, hC⟩ := h.norm.bddAbove_range
      exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
    · refine ⟨max ‖(1 - m)⁻¹‖ ‖(1 + m)⁻¹‖, fun k => ?_⟩
      have h : x ^ k = 1 ∨ x ^ k = -1 := eq_or_eq_neg_of_abs_eq (by rw [abs_pow, hx, one_pow])
      rcases h with h | h <;> simp [h]
  refine .of_norm_bounded (hf.abs.mul_right C) fun k => ?_
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _)

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 6

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch6

namespace Entry17Stirlingcoeffs

open scoped BigOperators
open Filter Finset Topology

noncomputable section

/-- **Ramanujan's identity for $\sum_k (a + kb) \nu^k / (1 - m x^k)$.** Let $a, b, m, \nu, x$ be
real numbers with $|x| \le 1$, $|\nu| < 1$ and $m \ne 0$, such that $|m \nu| < 1$ if $|x| = 1$,
and such that $1 - m x^k \ne 0$ for every integer $k \ge 0$ (here $x^0 = 1$). Then
$1 - \nu x^k \ne 0$ for every $k \ge 0$, the series
$L = \sum_{k=0}^{\infty} \frac{(a + kb) \, \nu^k}{1 - m x^k}$,
$F = \sum_{k=0}^{\infty} \frac{(a + kb) (1 - m \nu x^{2k}) (m \nu x^k)^k}{(1 - m x^k)(1 - \nu x^k)}$
and $G = \sum_{k=0}^{\infty} \frac{(m \nu x^k)^{k+1}}{(1 - \nu x^k)^2}$ are summable, and
$L = F + \frac{b}{m} G$.

Proves `Wanted` entry `ramanujan_part1_ch6_entry17_stirlingcoeffs`.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 6.
-/
theorem ramanujan_part1_ch6_entry17_stirlingcoeffs
    (a b m nu x : ℝ)
    (hx : |x| ≤ 1) (hnu : |nu| < 1)
    (hboundary : |x| = 1 → |m * nu| < 1)
    (hm : m ≠ 0)
    (hmx : ∀ k : ℕ, 1 - m * x ^ k ≠ 0) :
    let leftTerm := fun k : ℕ =>
      (a + (k : ℝ) * b) * nu ^ k / (1 - m * x ^ k)
    let firstTerm := fun k : ℕ =>
      ((a + (k : ℝ) * b) * (1 - m * nu * x ^ (2 * k)) *
          (m * nu * x ^ k) ^ k) /
        ((1 - m * x ^ k) * (1 - nu * x ^ k))
    let secondTerm := fun k : ℕ =>
      (m * nu * x ^ k) ^ (k + 1) / (1 - nu * x ^ k) ^ 2
    (∀ k : ℕ, 1 - nu * x ^ k ≠ 0) ∧
      Summable leftTerm ∧ Summable firstTerm ∧ Summable secondTerm ∧
      ∑' k, leftTerm k =
        ∑' k, firstTerm k + b / m * ∑' k, secondTerm k := by
  intro leftTerm firstTerm secondTerm
  have hr (k : ℕ) : ‖nu * x ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt hnu
  have hnux (k : ℕ) : 1 - nu * x ^ k ≠ 0 := (sub_pos.2 (lt_of_abs_lt (hr k))).ne'
  have hnum : Summable fun k : ℕ => (a + k * b) * nu ^ k :=
    (((summable_geometric_of_norm_lt_one hnu).mul_left a).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnu).summable.mul_left b)).congr fun k => by ring
  have hleft : Summable leftTerm := summable_div_one_sub_mul_pow hnum m hx
  -- the sums `q` of `(a + i b) νᵏ (m xᵏ)ⁱ` and `s` of `(1 + j) νᵏ (m xᵏ)ⁱ` over `i, j ≥ 0`, where
  -- `k = i + j + 1`
  obtain ⟨q, hq⟩ := double_summable hx hnu hboundary a b 0
  obtain ⟨s, hs⟩ := double_summable hx hnu hboundary 1 0 1
  -- `q` and `m s` as series over `i`
  have hrow : HasSum (fun i : ℕ => (a + i * b) * nu ^ i * (m * x ^ i) ^ i * (nu * x ^ i) *
      (1 - nu * x ^ i)⁻¹) q := hq.prod_fiberwise fun i =>
    ((hasSum_geometric_of_norm_lt_one (hr i)).mul_left _).congr_fun fun j => by ring
  have hsecond : HasSum secondTerm (m * s) := (hs.mul_left m).prod_fiberwise fun i => by
    have h := (hasSum_succ_mul_geometric (hr i)).mul_left ((m * nu * x ^ i) ^ (i + 1))
    rw [← div_eq_mul_one_div] at h
    exact h.congr_fun fun j => by ring
  -- `q + b s`, the sum of `(a + k b) νᵏ (m xᵏ)ⁱ`, as a series over `k`
  have hdiag : HasSum (fun k : ℕ => ∑ i ∈ range k, (a + k * b) * nu ^ k * (m * x ^ k) ^ i)
      (q + b * s) :=
    hasSum_sum_range ((hq.add (hs.mul_left b)).congr_fun fun p => by push_cast; ring)
  have hfirst : HasSum firstTerm (∑' k, leftTerm k - (q + b * s) + q) :=
    ((hleft.hasSum.sub hdiag).add hrow).congr_fun fun k => by
      have h1 := hmx k
      have h2 := hnux k
      simp only [firstTerm, leftTerm]
      rw [← mul_sum, eq_div_of_mul_eq h1 (geom_sum_mul_neg _ _)]
      field_simp
      ring
  refine ⟨hnux, hleft, hfirst.summable, hsecond.summable, ?_⟩
  rw [hfirst.tsum_eq, hsecond.tsum_eq, ← mul_assoc, div_mul_cancel₀ _ hm]
  ring

end
end Entry17Stirlingcoeffs
end MathlibExt.Analysis.Ramanujan.Part1Ch6
end
