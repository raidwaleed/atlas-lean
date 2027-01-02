/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 6, Entry 5

The factorial series `C(x) = ∑_{j ≥ 0} (-1)ʲ / ((x + 1) ⋯ (x + j + 1))` converges for `0 < x` and
has the asymptotic expansion `C(x) ~ ∑_{j ≥ 0} (-1)ʲ B_{j+1} / x^{j+1}` as `x → ∞`, where `B_n` is
the `n`-th Bell number.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch6

namespace Entry5Digamma

open Asymptotics Filter Finset

noncomputable section

/-- **Terms of Ramanujan's factorial series.** For a real number $x$ and a natural number $j$,
the $j$-th term of Ramanujan's factorial series is $(-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$,
read as $0$ when the denominator vanishes. -/
def chapter6Section13ExampleCTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j /
    ∏ r ∈ range (j + 1), (x + (r + 1 : ℕ))

/-- **Ramanujan's factorial series.** For a real number $x$, $C(x)$ is the sum
$\sum_{j \ge 0} (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$ of Ramanujan's factorial series,
where a term is read as $0$ when its denominator vanishes and the sum is taken to be $0$ when
the series is not summable.

The series is summable for every $x > 0$. -/
def chapter6Section13ExampleCSum (x : ℝ) : ℝ :=
  ∑' j : ℕ, chapter6Section13ExampleCTerm x j

/-- For real numbers `0 ≤ y ≤ x`, the `j`-th term of the factorial series at `x` is at most the
`j`-th term at `y` in absolute value. -/
private lemma norm_CTerm_anti {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (j : ℕ) :
    ‖chapter6Section13ExampleCTerm x j‖ ≤ ‖chapter6Section13ExampleCTerm y j‖ := by
  have h : 0 < ∏ r ∈ range (j + 1), (y + (r + 1 : ℕ)) := prod_pos fun r _ => by positivity
  have h' : ∏ r ∈ range (j + 1), (y + (r + 1 : ℕ)) ≤ ∏ r ∈ range (j + 1), (x + (r + 1 : ℕ)) := by
    gcongr
  unfold chapter6Section13ExampleCTerm
  rw [norm_div, norm_div, Real.norm_of_nonneg h.le, Real.norm_of_nonneg (h.le.trans h')]
  gcongr

/-- **Convergence of Ramanujan's factorial series.** For every real $x > 0$, the series
$\sum_{j \ge 0} (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$ is summable.

Its $j$-th term is bounded in absolute value by $1 / (j + 1)!$. -/
theorem summable_chapter6Section13ExampleCTerm (x : ℝ) (hx : 0 < x) :
    Summable (chapter6Section13ExampleCTerm x) := by
  refine .of_norm_bounded ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial 1))
    fun j => (norm_CTerm_anti le_rfl hx.le j).trans_eq ?_
  unfold chapter6Section13ExampleCTerm
  simp only [zero_add, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  simp

@[simp]
theorem chapter6Section13ExampleCTerm_zero (x : ℝ) :
    chapter6Section13ExampleCTerm x 0 = 1 / (x + 1) := by
  unfold chapter6Section13ExampleCTerm
  simp

/-- **Recursion for the terms of Ramanujan's factorial series.** Write
$c_j(x) = (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$ for the $j$-th term of Ramanujan's
factorial series, with division by $0$ read as $0$. For every real $x$ and every natural number
$j$, $c_{j+1}(x) = -\frac{1}{x + 1} \, c_j(x + 1)$. -/
theorem chapter6Section13ExampleCTerm_succ (x : ℝ) (j : ℕ) :
    chapter6Section13ExampleCTerm x (j + 1) =
      (-1 / (x + 1)) * chapter6Section13ExampleCTerm (x + 1) j := by
  unfold chapter6Section13ExampleCTerm
  simp only [prod_range_succ' _ (j + 1), Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    ← add_assoc, add_right_comm x 1, pow_succ]
  field_simp

/-- **Functional equation of Ramanujan's factorial series.** Let
$C(x) = \sum_{j \ge 0} (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$ be Ramanujan's factorial
series. For every real $x > 0$, $C(x) = \frac{1}{x + 1} - \frac{C(x + 1)}{x + 1}$. -/
theorem chapter6Section13ExampleCSum_eq (x : ℝ) (hx : 0 < x) :
    chapter6Section13ExampleCSum x =
      1 / (x + 1) - chapter6Section13ExampleCSum (x + 1) / (x + 1) := by
  unfold chapter6Section13ExampleCSum
  rw [(summable_chapter6Section13ExampleCTerm x hx).tsum_eq_zero_add]
  simp only [chapter6Section13ExampleCTerm_zero, chapter6Section13ExampleCTerm_succ, tsum_mul_left]
  ring

/-- For a function `f : ℝ → ℝ` and a natural number `a`, if `f x = O(1 / x ^ a)` as `x → ∞`, then
`f (x + 1) / (x + 1) = O(1 / x ^ (a + 1))` as `x → ∞`. -/
private lemma isBigO_shift_div {f : ℝ → ℝ} {a : ℕ} (hf : f =O[atTop] fun x => 1 / x ^ a) :
    (fun x => f (x + 1) / (x + 1)) =O[atTop] fun x => 1 / x ^ (a + 1) := by
  refine ((hf.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id)).mul
    (isBigO_refl (fun x : ℝ => (x + 1)⁻¹) atTop)).trans (.of_bound' ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, id, ← div_eq_mul_inv, div_div, ← pow_succ,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

/-- Let `f : ℝ → ℝ` and `a : ℕ → ℝ`. If `∑ m, a m / x ^ (m + 1)` has sum `f x` for every real
`x ≥ 2`, then, for every natural number `n`, as `x → ∞`,
`f x = ∑ m < n, a m / x ^ (m + 1) + O(1 / x ^ (n + 1))`. -/
private lemma isBigO_sub_sum_range {f : ℝ → ℝ} {a : ℕ → ℝ} (n : ℕ)
    (h : ∀ x, 2 ≤ x → HasSum (fun m => a m / x ^ (m + 1)) (f x)) :
    (fun x => f x - ∑ m ∈ range n, a m / x ^ (m + 1)) =O[atTop] fun x => 1 / x ^ (n + 1) := by
  obtain ⟨C, hC⟩ : Summable fun i => ‖a (i + n) / 2 ^ (i + n + 1)‖ * 2 ^ (n + 1) :=
    ((summable_nat_add_iff n).2 (h 2 le_rfl).summable).abs.mul_right _
  refine .of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  refine ((hasSum_nat_add_iff' n).2 (h x hx)).norm_le_of_bounded (hC.mul_right _) fun i => ?_
  have hx0 : 0 < x := by linarith
  simp only [add_assoc i, pow_add _ i, norm_div, norm_mul, norm_pow, norm_one, Real.norm_ofNat,
    Real.norm_of_nonneg hx0.le]
  field_simp
  gcongr

/-- For natural numbers `m < n`, `B_{m + 1} = ∑ k < n, m.choose k * B_k`, where `B_k` is the `k`-th
Bell number. -/
private lemma bell_succ_eq_sum_range {m n : ℕ} (h : m < n) :
    (m + 1).bell = ∑ k ∈ range n, m.choose k * k.bell := by
  rw [Nat.bell_succ', Nat.antidiagonal_eq_map', sum_map]
  refine sum_subset_zero_on_sdiff (range_subset_range.2 h) (fun k hk => ?_) fun k hk => ?_
  · rw [Nat.choose_eq_zero_of_lt (by simpa using (mem_sdiff.1 hk).2), zero_mul]
  · exact congrArg (· * k.bell) (Nat.choose_symm (mem_range_succ_iff.1 hk))

/-- For every natural number `n`, as `x → ∞`, `∑ k < n, (-1) ^ k * B_k / (x + 1) ^ (k + 1)` equals
`∑ m < n, (-1) ^ m * B_{m + 1} / x ^ (m + 1) + O(1 / x ^ (n + 1))`, where `B_k` is the `k`-th Bell
number. -/
private lemma isBigO_sum_bell (n : ℕ) :
    (fun x : ℝ => ∑ k ∈ range n, (-1) ^ k * (k.bell : ℝ) / (x + 1) ^ (k + 1) -
        ∑ m ∈ range n, (-1) ^ m * ((m + 1).bell : ℝ) / x ^ (m + 1))
      =O[atTop] fun x => 1 / x ^ (n + 1) := by
  have h (x : ℝ) (hx : 2 ≤ x) :
      HasSum (fun m => (-1) ^ m * (∑ k ∈ range n, m.choose k * k.bell : ℕ) / x ^ (m + 1))
        (∑ k ∈ range n, (-1) ^ k * (k.bell : ℝ) / (x + 1) ^ (k + 1)) := by
    have hx0 : 0 < x := by linarith
    have hr : ‖-1 / x‖ < 1 := by
      rw [norm_div, norm_neg, norm_one, Real.norm_of_nonneg hx0.le, div_lt_one hx0]
      linarith
    simp only [Nat.cast_sum, mul_sum, sum_div]
    refine hasSum_sum fun k _ => ?_
    convert (hasSum_descFactorial_mul_geometric_of_norm_lt_one k hr).mul_left
      (k.bell / (k.factorial * x)) using 1
    · ext m
      rw [Nat.descFactorial_eq_factorial_mul_choose, div_pow, pow_succ]
      push_cast
      field_simp
    · rw [div_pow, show 1 - -1 / x = (x + 1) / x by field_simp; ring, div_pow, pow_succ x]
      field_simp
  refine (isBigO_sub_sum_range n h).congr_left fun x => congrArg _ (sum_congr rfl fun m hm => ?_)
  rw [bell_succ_eq_sum_range (mem_range.1 hm)]

/-- **Asymptotic expansion of Ramanujan's factorial series.** Let
$C(x) = \sum_{j \ge 0} (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$ be Ramanujan's factorial
series and let $B_n$ denote the $n$-th Bell number. For every natural number $N$,
$$C(x) - \sum_{j=0}^{N-1} \frac{(-1)^j B_{j+1}}{x^{j+1}} = O\left(\frac{1}{x^{N+1}}\right)
\quad \text{as } x \to \infty.$$ -/
theorem isBigO_chapter6Section13ExampleCSum_sub_sum_bell (N : ℕ) :
    (fun x : ℝ => chapter6Section13ExampleCSum x -
        ∑ j ∈ range N, (-1 : ℝ) ^ j * ((j + 1).bell : ℝ) / x ^ (j + 1))
      =O[atTop] (fun x : ℝ => 1 / x ^ (N + 1)) := by
  induction N with
  | zero =>
    -- `C` is bounded on `[1, ∞)`, and `C x = (1 - C (x + 1)) / (x + 1)` for `x > 0`
    have h : chapter6Section13ExampleCSum =O[atTop] fun x : ℝ => 1 / x ^ 0 := by
      refine .of_bound (∑' j, |chapter6Section13ExampleCTerm 1 j|) ?_
      filter_upwards [eventually_ge_atTop 1] with x hx
      unfold chapter6Section13ExampleCSum
      simpa using tsum_of_norm_bounded (summable_chapter6Section13ExampleCTerm 1 one_pos).abs.hasSum
        (norm_CTerm_anti zero_le_one hx)
    refine (isBigO_shift_div ((isBigO_refl _ _).sub h)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [chapter6Section13ExampleCSum_eq x hx, sub_div]
  | succ n ih =>
    -- for `x > 0`, the remainder for `n + 1` at `x` is the difference bounded in `isBigO_sum_bell`
    -- minus `1 / (x + 1)` times the remainder for `n` at `x + 1`
    refine ((isBigO_sum_bell (n + 1)).sub (isBigO_shift_div ih)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [sum_range_succ' _ n, chapter6Section13ExampleCSum_eq x hx, pow_succ, ← div_div,
      ← sum_div, mul_neg_one, neg_mul, neg_div, sum_neg_distrib, Nat.bell_zero, Nat.cast_one]
    ring

/-- **Convergence and asymptotic expansion of Ramanujan's factorial series.** Let
$c_j(x) = (-1)^j / ((x + 1)(x + 2) \cdots (x + j + 1))$, let $C(x) = \sum_{j \ge 0} c_j(x)$,
and let $B_n$ denote the $n$-th Bell number. For all sufficiently large real $x$, $x > 0$ and the
series $\sum_{j \ge 0} c_j(x)$ is summable; and for every natural number $N$,
$$C(x) - \sum_{j=0}^{N-1} \frac{(-1)^j B_{j+1}}{x^{j+1}} = O\left(\frac{1}{x^{N+1}}\right)
\quad \text{as } x \to \infty.$$

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 6.
Proves `Wanted` entry `ramanujan_part1_ch6_entry5_digamma`.
-/
theorem ramanujan_part1_ch6_entry5_digamma :
    (∀ᶠ x : ℝ in atTop,
        0 < x ∧ Summable (chapter6Section13ExampleCTerm x)) ∧
      ∀ N : ℕ, Asymptotics.IsBigO atTop
        (fun x : ℝ => chapter6Section13ExampleCSum x -
          ∑ j ∈ range N,
            (-1 : ℝ) ^ j * ((j + 1).bell : ℝ) /
              x ^ (j + 1))
        (fun x : ℝ => 1 / x ^ (N + 1)) := by
  exact ⟨(eventually_gt_atTop 0).mono fun x hx =>
    ⟨hx, summable_chapter6Section13ExampleCTerm x hx⟩,
    isBigO_chapter6Section13ExampleCSum_sub_sum_bell⟩

end

end Entry5Digamma

end MathlibExt.Analysis.Ramanujan.Part1Ch6
