/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Inequality.ConcaveWelfare
public import Domains.Economics.Inequality.Gini
public import Domains.Economics.Inequality.ProgressiveTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Generalized Gini indices

Throughout: `x` is a vector of `n` incomes, `x ∘ Tuple.sort x` is the same vector in increasing
order, and `a` is a vector of `n` weights, where `a i` is the weight of the `i`-th lowest income,
counted from `0`.

* `rankWelfare a x`: the sum of the incomes in increasing order with the weights `a`.
* `generalizedGini a x`: the index `1 - rankWelfare a x / (μ ∑ a i)`, where `μ` is the mean income.
* `weymark_generalizedGini`: Weymark's results in one statement; its parts are the four theorems
  below.
* `rankWelfare_transfer_iff`: for nonnegative incomes, transfers from a richer to a poorer person of
  at most half the difference of their incomes never lower the welfare if and only if the weights
  are decreasing; then transfers of at most the whole difference do not lower it either; and Schur
  concavity on the nonnegative incomes is equivalent to the same condition.
* `generalizedGini_properties`: for decreasing nonnegative weights and nonnegative incomes, both
  with positive sums, the index lies in `[0, 1]`, it is `0` exactly for equal incomes or equal
  weights, it does not change if all incomes are multiplied by a positive number, and
  `μ (1 - generalizedGini a x)` is the equally distributed income with the same welfare.
* `generalizedGini_eq_gini`: for incomes whose sum is not `0`, the weights `2 (n - i) - 1` give the
  Gini coefficient `gini`.
* `antitone_rpow_weights`: the weights `(n - i) ^ δ - (n - i - 1) ^ δ` with `δ ≥ 1` are decreasing
  and nonnegative, with sum `n ^ δ`.

For the proof, the sum of incomes with decreasing weights is smallest if the incomes are in
increasing order, and a transfer of at most the difference of the two incomes gives a mean of the
old vector and the one with the two incomes exchanged. For positive sums of the weights and of the
incomes, the index is a sum of the products `(a i - a j) (s j - s i)` over all pairs, up to a
positive factor, where `s` is the vector of incomes in increasing order.
-/

public section

open Finset

namespace MathlibExt.Economics.Inequality

variable {n : ℕ}

/-- **Rank-dependent linear welfare.** For weights `a` and incomes `x`, the sum of the incomes in
increasing order, where the `i`-th lowest one, counted from `0`, has the weight `a i`. -/
@[expose] noncomputable def rankWelfare (a x : Fin n → ℝ) : ℝ := ∑ i, a i * x (Tuple.sort x i)

/-- **Generalized Gini index.** For weights `a` and incomes `x` with mean `μ`, the number
`1 - rankWelfare a x / (μ ∑ a i)`. It is meant for `μ > 0` and `∑ a i > 0`. If `μ ∑ a i = 0`, the
division gives `0` and the index is `1`. -/
@[expose] noncomputable def generalizedGini (a x : Fin n → ℝ) : ℝ :=
  1 - rankWelfare a x / ((∑ i, x i) / n * ∑ i, a i)

/-- For an increasing vector of incomes, the rank-dependent welfare is `∑ i, a i * x i`. -/
private theorem rankWelfare_of_monotone (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : Monotone x) :
    rankWelfare a x = ∑ i, a i * x i := by
  rw [rankWelfare, Tuple.sort_eq_refl_iff_monotone.mpr hx]
  rfl

/-- For decreasing weights, the rank-dependent welfare of `x` is at most `∑ i, a i * x (σ i)`, for
every permutation `σ`. -/
private theorem rankWelfare_le {a : Fin n → ℝ} (ha : Antitone a) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : rankWelfare a x ≤ ∑ i, a i * x (σ i) := by
  have hanti : Antivary a (x ∘ Tuple.sort x) := ha.antivary (Tuple.monotone_sort x)
  have h := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ.trans (Tuple.sort x).symm)
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  simp

/-- For neighbouring positions `i` and `j = i + 1`, the incomes `0, 1, …, n - 1` and the incomes
after a transfer of `1 / 2` from `j` to `i` are both increasing and nonnegative, and they differ
only at `i` and `j`. -/
private theorem step_vectors (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    let x : Fin n → ℝ := fun k => k
    let y := transfer x i j (1 / 2)
    Monotone x ∧ Monotone y ∧ (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ i ≠ j ∧
      ∀ k, y k - x k = (if k = i then 1 / 2 else 0) - if k = j then 1 / 2 else 0 := by
  intro x y
  have hne : i ≠ j := fun h => by
    rw [h] at hij
    omega
  have hy (k : Fin n) : y k - x k = (if k = i then 1 / 2 else 0) - if k = j then 1 / 2 else 0 := by
    simp only [y, transfer, Function.update_apply, x]
    by_cases h1 : k = j
    · have h2 : k ≠ i := fun h => hne (h.symm.trans h1)
      simp only [h1, ite_true, ite_eq_right (h1 ▸ h2)]
      ring
    · by_cases h2 : k = i
      · simp only [h2, ite_true, ite_eq_right hne]
        ring
      · simp only [h1, h2, ite_false]
        ring
  have hx : Monotone x := fun k l h => by
    simp only [x]
    exact_mod_cast h
  have hij' : (j : ℝ) = i + 1 := by exact_mod_cast hij
  have hyv (k : Fin n) : y k = k + ((if k = i then 1 / 2 else 0) - if k = j then 1 / 2 else 0) := by
    have := hy k
    simp only [x] at this
    linarith
  have hymono : Monotone y := by
    intro k l hkl
    rcases hkl.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
    rw [hyv, hyv]
    by_cases ki : k = i
    · subst ki
      by_cases lj : l = j
      · subst lj
        simp only [ite_true, ite_eq_right hne, ite_eq_right hne.symm]
        linarith
      · simp only [ite_true, ite_eq_right hne, ite_eq_right lj, ite_eq_right hlt.ne']
        linarith
    · simp only [ite_eq_right ki]
      by_cases kj : k = j <;> by_cases li : l = i <;> by_cases lj : l = j <;>
        simp only [kj, li, lj, ite_true, ite_false, hne, hne.symm] at * <;>
        linarith
  refine ⟨hx, hymono, fun k => Nat.cast_nonneg _, fun k => ?_, hne, hy⟩
  rw [hyv]
  by_cases kj : k = j
  · rw [kj]
    simp only [ite_true, ite_eq_right hne.symm]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  · simp only [ite_eq_right kj]
    split_ifs <;> positivity

/-- A vector whose entry at each position is at least the next one is decreasing. -/
private theorem antitone_of_step {a : Fin n → ℝ}
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → a j ≤ a i) : Antitone a := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m => exact Fin.antitone_iff_succ_le.mpr fun i => h _ _ (by simp)

/-- If two vectors differ only by `1 / 2` more at the position `i` and `1 / 2` less at `j`, then
their sums with the weights `a` differ by `(a i - a j) / 2`. -/
private theorem sum_mul_step (a : Fin n → ℝ) {x y : Fin n → ℝ} {i j : Fin n}
    (h : ∀ k, y k - x k = (if k = i then 1 / 2 else 0) - if k = j then 1 / 2 else 0) :
    ∑ k, a k * y k - ∑ k, a k * x k = (a i - a j) / 2 := by
  have h1 (k : Fin n) : a k * y k - a k * x k =
      (if k = i then a i / 2 else 0) - if k = j then a j / 2 else 0 := by
    rw [← mul_sub, h, mul_sub]
    congr 1
    · split_ifs with hk
      · rw [hk]
        ring
      · ring
    · split_ifs with hk
      · rw [hk]
        ring
      · ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_univ i), ite_eq_left (mem_univ j)]
  ring

/-- For decreasing weights and `0 ≤ δ ≤ x j - x i`, a transfer of `δ` from `j` to `i` does not lower
the rank-dependent welfare. -/
private theorem rankWelfare_le_transfer {a : Fin n → ℝ} (ha : Antitone a) (x : Fin n → ℝ)
    {i j : Fin n} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ x j - x i) :
    rankWelfare a x ≤ rankWelfare a (transfer x i j δ) := by
  set y := transfer x i j δ with hy
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c * (x j - x i) = δ := by
    rcases h0.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul, h]⟩
    · have hd : 0 < x j - x i := h.trans_le h1
      exact ⟨δ / (x j - x i), by positivity, (div_le_one hd).mpr h1, div_mul_cancel₀ _ hd.ne'⟩
  have hval (k : Fin n) : y k = (1 - c) * x k + c * x (Equiv.swap i j k) := by
    simp only [hy, transfer, Function.update_apply]
    by_cases h1 : k = j
    · rw [ite_eq_left h1, h1, Equiv.swap_apply_right]
      linarith
    · by_cases h2 : k = i
      · rw [ite_eq_right h1, ite_eq_left h2, h2, Equiv.swap_apply_left]
        linarith
      · rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
        ring
  have e : rankWelfare a y = (1 - c) * ∑ k, a k * x (Tuple.sort y k) +
      c * ∑ k, a k * x (((Tuple.sort y).trans (Equiv.swap i j)) k) := by
    rw [rankWelfare, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hval, Equiv.trans_apply]
    ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left (rankWelfare_le ha x (Tuple.sort y)) (sub_nonneg.mpr hc1)
  have h3 := mul_le_mul_of_nonneg_left
    (rankWelfare_le ha x ((Tuple.sort y).trans (Equiv.swap i j))) hc0
  linarith

/-- For decreasing weights `a` and a vector `d` whose partial sums from the first position are
nonnegative and whose total is `0`, the sum `∑ i, a i * d i` is nonnegative. -/
private theorem sum_mul_nonneg_of_partial_sums {a d : Fin n → ℝ} (ha : Antitone a)
    (hd : ∀ m : ℕ, 0 ≤ ∑ i with i.val < m, d i) (h0 : ∑ i, d i = 0) : 0 ≤ ∑ i, a i * d i := by
  let A : ℕ → ℝ := fun k => if h : k < n then a ⟨k, h⟩ else 0
  let D : ℕ → ℝ := fun k => if h : k < n then d ⟨k, h⟩ else 0
  have hA (i : Fin n) : a i = A i := by simp [A]
  have hD (i : Fin n) : d i = D i := by simp [D]
  have hpart (m : ℕ) (hm : m ≤ n) : ∑ i with i.val < m, d i = ∑ k ∈ range m, D k := by
    rw [Finset.sum_filter, Finset.sum_congr rfl fun i _ => by rw [hD i],
      Fin.sum_univ_eq_sum_range (fun k => if k < m then D k else 0) n, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have htot : ∑ k ∈ range n, D k = 0 := by
    rw [← h0, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hD i).symm
  have e : ∑ i, a i * d i = ∑ k ∈ range n, A k • D k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => A k • D k)]
    exact Finset.sum_congr rfl fun i _ => by rw [hA, hD, smul_eq_mul]
  rw [e, Finset.sum_range_by_parts, htot, smul_zero, zero_sub, neg_nonneg]
  refine Finset.sum_nonpos fun k hk => ?_
  have hk' : k + 1 < n := by
    have := Finset.mem_range.mp hk
    omega
  have h1 : A (k + 1) ≤ A k := by
    have h : a ⟨k + 1, hk'⟩ ≤ a ⟨k, by omega⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ k))
    rwa [hA, hA] at h
  have h2 := hd (k + 1)
  rw [hpart _ hk'.le] at h2
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) h2

/-- **Transfers and Schur concavity for rank-dependent welfare.** Let `a` be a vector of `n`
weights. The following are equivalent:

* Pigou–Dalton principle: for all nonnegative incomes `x`, all `i ≠ j` and `0 ≤ 2 δ ≤ x j - x i`,
  the transfer of `δ` from `j` to `i` does not lower `rankWelfare a`; for decreasing weights this
  holds even for `0 ≤ δ ≤ x j - x i`;
* Schur concavity: `rankWelfare a y ≤ rankWelfare a x` for all nonnegative incomes `x` and `y` with
  the same total such that, for every `m`, the `m` lowest incomes of `y` have at most the sum of the
  `m` lowest incomes of `x`;
* the weights are decreasing: `a i ≥ a j` for `i ≤ j`.

This includes the case `n ≥ 2` and nonnegative weights with positive sum.

Source: J. A. Weymark, *Generalized Gini inequality indices*, Mathematical Social Sciences 1 (1981),
409–430 (not read; unverified). The proof is derived here. -/
theorem rankWelfare_transfer_iff (a : Fin n → ℝ) :
    ((∀ (x : Fin n → ℝ) (i j : Fin n) (δ : ℝ), (∀ k, 0 ≤ x k) → i ≠ j → 0 ≤ δ →
      2 * δ ≤ x j - x i → rankWelfare a x ≤ rankWelfare a (transfer x i j δ)) ↔ Antitone a) ∧
    (Antitone a → ∀ (x : Fin n → ℝ) (i j : Fin n) (δ : ℝ), (∀ k, 0 ≤ x k) → i ≠ j → 0 ≤ δ →
      δ ≤ x j - x i → rankWelfare a x ≤ rankWelfare a (transfer x i j δ)) ∧
    ((∀ x y : Fin n → ℝ, (∀ k, 0 ≤ x k) → (∀ k, 0 ≤ y k) → ∑ i, x i = ∑ i, y i →
      (∀ m : ℕ,
        ∑ i with i.val < m, y (Tuple.sort y i) ≤ ∑ i with i.val < m, x (Tuple.sort x i)) →
        rankWelfare a y ≤ rankWelfare a x) ↔ Antitone a) := by
  have hsort {z : Fin n → ℝ} (hz : Monotone z) (i : Fin n) : z (Tuple.sort z i) = z i := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hz]
    rfl
  refine ⟨⟨fun h => antitone_of_step fun i j hij => ?_, fun ha x i j δ _ _ h0 h1 =>
    rankWelfare_le_transfer ha x h0 (by linarith)⟩,
    fun ha x i j δ _ _ h0 h1 => rankWelfare_le_transfer ha x h0 h1,
    ⟨fun h => antitone_of_step fun i j hij => ?_,
    fun ha x y _ _ hsum hpart => ?_⟩⟩
  · obtain ⟨hx, hy, hx0, hy0, hne, hdiff⟩ := step_vectors i j hij
    have hij' : (j : ℝ) = i + 1 := by exact_mod_cast hij
    have h1 := h _ i j (1 / 2) hx0 hne (by norm_num) (by linarith)
    rw [rankWelfare_of_monotone a hx, rankWelfare_of_monotone a hy] at h1
    linarith [sum_mul_step a hdiff]
  · obtain ⟨hx, hy, hx0, hy0, hne, hdiff⟩ := step_vectors i j hij
    have h1 := h _ _ hy0 hx0 (sum_transfer _ hne _) fun m => ?_
    · rw [rankWelfare_of_monotone a hx, rankWelfare_of_monotone a hy] at h1
      linarith [sum_mul_step a hdiff]
    · simp only [hsort hx, hsort hy]
      rw [← sub_nonneg, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => hdiff k,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_ge (j : ℕ) m with h2 | h2
      · rw [ite_eq_left (show (i : ℕ) < m by omega), ite_eq_left h2, sub_self]
      · rw [ite_eq_right (not_lt.mpr h2), sub_zero]
        split_ifs <;> norm_num
  · have h1 := sum_mul_nonneg_of_partial_sums
      (d := fun i => x (Tuple.sort x i) - y (Tuple.sort y i)) ha
      (fun m => by
        rw [Finset.sum_sub_distrib]
        exact sub_nonneg.mpr (hpart m))
      (by rw [Finset.sum_sub_distrib, Equiv.sum_comp, Equiv.sum_comp, hsum, sub_self])
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    exact sub_nonneg.mp h1

/-- For any two vectors `a` and `s` of length `n`, the sum of `(a i - a j) (s i - s j)` over all
pairs is `2 (n ∑ a i s i - (∑ a i) (∑ s i))`. -/
private theorem chebyshev (a s : Fin n → ℝ) :
    ∑ i, ∑ j, (a i - a j) * (s i - s j) =
      2 * (n * ∑ i, a i * s i - (∑ i, a i) * ∑ i, s i) := by
  have h : ∀ i j, (a i - a j) * (s i - s j) = a i * s i + a j * s j - a i * s j - a j * s i :=
    fun i j => by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Properties of the generalized Gini indices.** Let the weights `a` be decreasing and
nonnegative with positive sum, and let the incomes `x` be nonnegative with positive sum and mean
`μ`. Then

1. `0 ≤ generalizedGini a x ≤ 1`;
2. `generalizedGini a x = 0` if and only if all incomes are equal or all weights are equal;
3. `generalizedGini a (t x) = generalizedGini a x` for every `t > 0`;
4. `μ (1 - generalizedGini a x)` is the only number `ξ` such that `n` people with the income `ξ`
   have the same welfare as `x`.

Source: J. A. Weymark, *Generalized Gini inequality indices*, Mathematical Social Sciences 1 (1981),
409–430 (not read; unverified). The proof is derived here. -/
theorem generalizedGini_properties {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hapos : 0 < ∑ i, a i) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxpos : 0 < ∑ i, x i) :
    (0 ≤ generalizedGini a x ∧ generalizedGini a x ≤ 1) ∧
      (generalizedGini a x = 0 ↔ (∀ i j, x i = x j) ∨ ∀ i j, a i = a j) ∧
      (∀ t : ℝ, 0 < t → generalizedGini a (t • x) = generalizedGini a x) ∧
      ∀ ξ : ℝ, rankWelfare a (fun _ => ξ) = rankWelfare a x ↔
        ξ = (∑ i, x i) / n * (1 - generalizedGini a x) := by
  have hn : 0 < n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    simp at hxpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : Fin n → ℝ := fun i => x (Tuple.sort x i) with hs
  have hsmono : Monotone s := Tuple.monotone_sort x
  have hsum : ∑ i, s i = ∑ i, x i := Equiv.sum_comp (Tuple.sort x) x
  have hC := chebyshev a s
  set C := ∑ i, ∑ j, (a i - a j) * (s i - s j) with hCdef
  have hterm (i j : Fin n) : (a i - a j) * (s i - s j) ≤ 0 := by
    rcases le_total i j with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha h)) (sub_nonpos.mpr (hsmono h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha h)) (sub_nonneg.mpr (hsmono h))
  have hC0 : C ≤ 0 := Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hterm i j
  have hW : rankWelfare a x = ∑ i, a i * s i := rfl
  have hI : generalizedGini a x = -C / (2 * (∑ i, x i) * ∑ i, a i) := by
    rw [generalizedGini, hW, hC, hsum]
    field_simp
    ring
  have hscale (t : ℝ) (ht : 0 < t) : rankWelfare a (t • x) = t * rankWelfare a x := by
    have h1 : (t • x) ∘ Tuple.sort (t • x) = (t • x) ∘ Tuple.sort x :=
      Tuple.unique_monotone (Tuple.monotone_sort _) fun i j hij =>
        mul_le_mul_of_nonneg_left (hsmono hij) ht.le
    rw [rankWelfare, rankWelfare, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congrFun h1 i
    simp only [Function.comp_apply] at h2
    rw [h2, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun t ht => ?_, fun ξ => ?_⟩
  · rw [hI]
    exact div_nonneg (neg_nonneg.mpr hC0) (by positivity)
  · rw [generalizedGini, sub_le_self_iff]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (hx _)) (by positivity)
  · rw [hI, div_eq_zero_iff, or_iff_left (by positivity), neg_eq_zero] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ => hterm i j).mp h ⟨0, hn⟩ (mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm ⟨0, hn⟩ j).mp h1
      ⟨n - 1, by omega⟩ (mem_univ _)
    have hbot (i : Fin n) : (⟨0, hn⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have htop (i : Fin n) : i ≤ (⟨n - 1, by omega⟩ : Fin n) := by
      rw [Fin.le_def]
      have := i.2
      simp only
      omega
    rcases mul_eq_zero.mp h2 with h3 | h3
    · right
      have h4 (i : Fin n) : a i = a ⟨0, hn⟩ :=
        le_antisymm (ha (hbot i)) ((sub_eq_zero.mp h3).le.trans (ha (htop i)))
      exact fun i j => (h4 i).trans (h4 j).symm
    · left
      have h4 (i : Fin n) : s i = s ⟨0, hn⟩ :=
        le_antisymm ((hsmono (htop i)).trans (sub_eq_zero.mp h3).ge) (hsmono (hbot i))
      have h5 (i : Fin n) : x i = s ⟨0, hn⟩ := by
        rw [← h4 ((Tuple.sort x).symm i), hs]
        simp
      exact fun i j => (h5 i).trans (h5 j).symm
  · have h1 : C = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases h with h | h
      · rw [show s i = s j from h _ _, sub_self, mul_zero]
      · rw [h i j, sub_self, zero_mul]
    rw [hI, h1, neg_zero, zero_div]
  · have h1 : ∑ i, (t • x) i = t * ∑ i, x i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [generalizedGini, generalizedGini, hscale t ht, h1]
    field_simp
  · have h1 : rankWelfare a (fun _ => ξ) = (∑ i, a i) * ξ := by
      rw [rankWelfare, Finset.sum_mul]
    rw [h1, generalizedGini, sub_sub_cancel]
    constructor
    · intro h
      rw [← h]
      field_simp
    · intro h
      rw [h]
      field_simp

/-- For an increasing vector `s` of length `n`, the sum of `|s i - s j|` over all pairs is
`2 ∑ s i (2 i + 1 - n)`, with positions counted from `0`. -/
private theorem sum_abs_sub_of_monotone {s : Fin n → ℝ} (hs : Monotone s) :
    ∑ i, ∑ j, |s i - s j| = 2 * ∑ i, s i * (2 * (i : ℝ) + 1 - n) := by
  let e : Fin n → Fin n → ℝ := fun i j => (if j < i then 1 else 0) - if i < j then 1 else 0
  have h1 (i j : Fin n) : |s i - s j| = s i * e i j + s j * e j i := by
    rcases lt_trichotomy i j with h | h | h
    · have h2 := hs h.le
      rw [abs_of_nonpos (by linarith)]
      simp only [e, ite_eq_left h, ite_eq_right h.not_gt]
      ring
    · subst h
      simp [e]
    · have h2 := hs h.le
      rw [abs_of_nonneg (by linarith)]
      simp only [e, ite_eq_left h, ite_eq_right h.not_gt]
      ring
  have h2 (i : Fin n) : ∑ j, e i j = 2 * (i : ℝ) + 1 - n := by
    have hi := i.2
    have h3 : ∑ j : Fin n, (if j < i then (1 : ℝ) else 0) = i := by
      rw [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    have h4 : ∑ j : Fin n, (if i < j then (1 : ℝ) else 0) = n - 1 - i := by
      rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_sub_distrib, h3, h4]
    ring
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => s j * e j i), ← two_mul]
  simp only [← Finset.mul_sum, h2]

/-- **The Gini coefficient is a generalized Gini index.** Let `x` be a vector of `n` incomes whose
sum is not `0`, with mean `μ`. For the weights `2 (n - i) - 1`, with `i` counted from `0`, the
generalized Gini index of `x` is the Gini coefficient `gini x`, and
`1 - gini x = 1 / (n ^ 2 μ) ∑ (2 (n - i) - 1) x_i`, where `x_i` is the `i`-th lowest income. -/
theorem generalizedGini_eq_gini (x : Fin n → ℝ) (hx : ∑ i, x i ≠ 0) :
    generalizedGini (fun i => 2 * (n - (i : ℝ)) - 1) x = gini x ∧
      1 - gini x = 1 / (n ^ 2 * ((∑ i, x i) / n)) *
        ∑ i : Fin n, (2 * (n - (i : ℝ)) - 1) * x (Tuple.sort x i) := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    obtain rfl : n = 0 := by exact_mod_cast h
    simp at hx
  have hsum : ∑ i, x (Tuple.sort x i) = ∑ i, x i := Equiv.sum_comp (Tuple.sort x) x
  have habs : ∑ i, ∑ j, |x i - x j| =
      ∑ i, ∑ j, |x (Tuple.sort x i) - x (Tuple.sort x j)| := by
    rw [← Equiv.sum_comp (Tuple.sort x)]
    exact Finset.sum_congr rfl fun i _ =>
      (Equiv.sum_comp (Tuple.sort x) fun j => |x (Tuple.sort x i) - x j|).symm
  have hw : ∑ i : Fin n, (2 * ((n : ℝ) - i) - 1) = n ^ 2 := by
    have h : ∑ i : Fin n, (i : ℝ) = n * (n - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) n]
      have h2 := Finset.sum_range_id_mul_two n
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have h3 := congrArg (Nat.cast : ℕ → ℝ) h2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h0, Nat.cast_sum, Nat.cast_ofNat,
          Nat.cast_one] at h3
        linarith
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  set S := ∑ i, x i with hS
  have hG : gini x = 1 - 1 / (n ^ 2 * (S / n)) *
      ∑ i : Fin n, (2 * (n - (i : ℝ)) - 1) * x (Tuple.sort x i) := by
    have h1 : ∑ i : Fin n, (2 * (n - (i : ℝ)) - 1) * x (Tuple.sort x i) =
        n * S - ∑ i, x (Tuple.sort x i) * (2 * (i : ℝ) + 1 - n) := by
      rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := sum_abs_sub_of_monotone (Tuple.monotone_sort x)
    simp only [Function.comp_apply] at h2
    rw [gini, habs, h2, h1, Fintype.card_fin, ← hS]
    field_simp
    ring
  refine ⟨?_, by rw [hG]; ring⟩
  rw [hG, generalizedGini, hw, rankWelfare, ← hS]
  field_simp

/-- **Weights of the single-parameter generalized Gini indices.** For every real number `δ ≥ 1` the
weights `(n - i) ^ δ - (n - i - 1) ^ δ`, for `i = 0, …, n - 1`, are decreasing in `i`. They are
nonnegative with sum `n ^ δ`, so for `n ≠ 0` they satisfy the hypotheses on the weights in
`generalizedGini_properties`. -/
theorem antitone_rpow_weights {δ : ℝ} (hδ : 1 ≤ δ) :
    (Antitone fun i : Fin n => ((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) ∧
      (∀ i : Fin n, 0 ≤ ((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) ∧
      ∑ i : Fin n, (((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) = (n : ℝ) ^ δ := by
  refine ⟨?_, fun i => ?_, ?_⟩
  rotate_left
  · have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    exact sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  · rw [Fin.sum_univ_eq_sum_range (fun k => ((n : ℝ) - k) ^ δ - ((n : ℝ) - k - 1) ^ δ) n]
    have h := Finset.sum_range_sub' (fun k : ℕ => ((n : ℝ) - k) ^ δ) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, sub_self,
      Real.zero_rpow (show δ ≠ 0 by linarith)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_sub]
  intro i j hij
  simp only
  have hi : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  set u : ℝ := n - j - 1 with hu
  set v : ℝ := n - i - 1 with hv
  have hu0 : 0 ≤ u := by linarith
  have huv : u ≤ v := by linarith
  have hconv := (convexOn_rpow hδ).2
  have hw : 0 < v + 1 - u := by linarith
  have h1 := hconv (show u ∈ Set.Ici (0 : ℝ) from hu0)
    (show v + 1 ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; linarith)
    (show 0 ≤ (v - u) / (v + 1 - u) from div_nonneg (by linarith) hw.le)
    (show 0 ≤ 1 / (v + 1 - u) from by positivity) (by field_simp; ring)
  have h2 := hconv (show u ∈ Set.Ici (0 : ℝ) from hu0)
    (show v + 1 ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; linarith)
    (show 0 ≤ 1 / (v + 1 - u) from by positivity)
    (show 0 ≤ (v - u) / (v + 1 - u) from div_nonneg (by linarith) hw.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (v - u) / (v + 1 - u) * u + 1 / (v + 1 - u) * (v + 1) = u + 1 by field_simp; ring] at h1
  rw [show 1 / (v + 1 - u) * u + (v - u) / (v + 1 - u) * (v + 1) = v by field_simp; ring] at h2
  have h3 : (v - u) / (v + 1 - u) + 1 / (v + 1 - u) = 1 := by field_simp; ring
  have h4 : (u + 1) ^ δ + v ^ δ ≤ u ^ δ + (v + 1) ^ δ := by
    have h5 := add_le_add h1 h2
    refine h5.trans (le_of_eq ?_)
    linear_combination (u ^ δ + (v + 1) ^ δ) * h3
  rw [show (n : ℝ) - j = u + 1 by ring, show (n : ℝ) - i = v + 1 by ring]
  linarith

/-- **Weymark's generalized Gini indices.** Let `a` be a vector of `n` weights; `a i` is the weight
of the `i`-th lowest income, counted from `0`.

1. The following are equivalent: the weights are decreasing; the Pigou–Dalton principle, that is,
   for all nonnegative incomes `x`, all `i ≠ j` and `0 ≤ 2 δ ≤ x j - x i`, the transfer of `δ` from
   `j` to `i` does not lower `rankWelfare a`; and Schur concavity, that is,
   `rankWelfare a y ≤ rankWelfare a x` for all nonnegative incomes `x` and `y` with the same total
   such that, for every `m`, the `m` lowest incomes of `y` have at most the sum of the `m` lowest
   incomes of `x`. For decreasing weights the principle holds even for `0 ≤ δ ≤ x j - x i`.
2. Let the weights be decreasing and nonnegative with positive sum, and let the incomes `x` be
   nonnegative with positive sum and mean `μ`. Then `0 ≤ generalizedGini a x ≤ 1`; the index is `0`
   if and only if all incomes are equal or all weights are equal; it does not change if all incomes
   are multiplied by the same `t > 0`; and `μ (1 - generalizedGini a x)` is the only number `ξ` such
   that `n` people with the income `ξ` have the same welfare as `x`.
3. For incomes `x` whose sum is not `0`, with mean `μ`, the weights `2 (n - i) - 1` give the Gini
   coefficient `gini x`, and `1 - gini x = 1 / (n ^ 2 μ) ∑ (2 (n - i) - 1) x_i`, where `x_i` is the
   `i`-th lowest income. For every real `δ ≥ 1` the weights `(n - i) ^ δ - (n - i - 1) ^ δ` are
   decreasing and nonnegative, with sum `n ^ δ`.

This includes the case `n ≥ 2` and nonnegative weights with positive sum.

Source: J. A. Weymark, *Generalized Gini inequality indices*, Mathematical Social Sciences 1 (1981),
409–430 (not read; unverified). The proof is derived here. -/
theorem weymark_generalizedGini (a : Fin n → ℝ) :
    (((∀ (x : Fin n → ℝ) (i j : Fin n) (δ : ℝ), (∀ k, 0 ≤ x k) → i ≠ j → 0 ≤ δ →
        2 * δ ≤ x j - x i → rankWelfare a x ≤ rankWelfare a (transfer x i j δ)) ↔ Antitone a) ∧
      (Antitone a → ∀ (x : Fin n → ℝ) (i j : Fin n) (δ : ℝ), (∀ k, 0 ≤ x k) → i ≠ j → 0 ≤ δ →
        δ ≤ x j - x i → rankWelfare a x ≤ rankWelfare a (transfer x i j δ)) ∧
      ((∀ x y : Fin n → ℝ, (∀ k, 0 ≤ x k) → (∀ k, 0 ≤ y k) → ∑ i, x i = ∑ i, y i →
        (∀ m : ℕ,
          ∑ i with i.val < m, y (Tuple.sort y i) ≤ ∑ i with i.val < m, x (Tuple.sort x i)) →
        rankWelfare a y ≤ rankWelfare a x) ↔ Antitone a)) ∧
    (Antitone a → (∀ i, 0 ≤ a i) → 0 < ∑ i, a i → ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      0 < ∑ i, x i →
        (0 ≤ generalizedGini a x ∧ generalizedGini a x ≤ 1) ∧
        (generalizedGini a x = 0 ↔ (∀ i j, x i = x j) ∨ ∀ i j, a i = a j) ∧
        (∀ t : ℝ, 0 < t → generalizedGini a (t • x) = generalizedGini a x) ∧
        ∀ ξ : ℝ, rankWelfare a (fun _ => ξ) = rankWelfare a x ↔
          ξ = (∑ i, x i) / n * (1 - generalizedGini a x)) ∧
    (∀ x : Fin n → ℝ, ∑ i, x i ≠ 0 →
      generalizedGini (fun i => 2 * (n - (i : ℝ)) - 1) x = gini x ∧
        1 - gini x = 1 / (n ^ 2 * ((∑ i, x i) / n)) *
          ∑ i : Fin n, (2 * (n - (i : ℝ)) - 1) * x (Tuple.sort x i)) ∧
    ∀ δ : ℝ, 1 ≤ δ →
      (Antitone fun i : Fin n => ((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) ∧
        (∀ i : Fin n, 0 ≤ ((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) ∧
        ∑ i : Fin n, (((n : ℝ) - i) ^ δ - ((n : ℝ) - i - 1) ^ δ) = (n : ℝ) ^ δ :=
  ⟨rankWelfare_transfer_iff a,
    fun ha ha0 hapos _ hx hxpos => generalizedGini_properties ha ha0 hapos hx hxpos,
    generalizedGini_eq_gini, fun _ => antitone_rpow_weights⟩

end MathlibExt.Economics.Inequality
