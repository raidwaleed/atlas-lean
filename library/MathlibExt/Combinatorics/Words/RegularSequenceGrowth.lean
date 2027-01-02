/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Words.RegularSequenceRepresentation
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A regular sequence of the growth `n ^ σ (log n) ^ l`

Throughout: `k ≥ 2` and `l ≥ 0` are integers, `σ` is a real number, and `a = k ^ σ`.

## Main definitions

* `growthBlock`: the square matrix of size `l + 1` with `a` on the diagonal, `1` on the first
  superdiagonal and `0` elsewhere.

## Main results

* `exists_isKRegularSequenceOver_isTheta`: there is a `k`-regular sequence over `ℤ[a]` with a
  linear representation in which all digit matrices are `growthBlock`. Its value at `n` is the
  binomial coefficient of the number `s` of digits of `n` over `l` times `a ^ (s - l)`, and `0` if
  `s < l`. It is positive for all large `n` and of the order `n ^ σ (log n) ^ l`.

## References

* D. Krenn and J. Shallit, "Decidability and k-regular sequences", Theoretical Computer Science 907
  (2022), 34–44, Remark 3.1 (not read; unverified).
-/

@[expose] public section

open Matrix Asymptotics Filter Topology

namespace MetaMathlibExt

-- The square matrix of size `l + 1` with `a` on the diagonal, `1` on the first superdiagonal and
-- `0` elsewhere.
def growthBlock {R : Type*} [Semiring R] (a : R) (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  .of fun i j => if i = j then a else if (i : ℕ) + 1 = j then 1 else 0

-- The entries of the powers of a Jordan block.
private theorem growthBlock_pow {R : Type*} [CommSemiring R] (a : R) (l s : ℕ) :
    ∀ i j : Fin (l + 1), (growthBlock a l ^ s) i j =
      if (i : ℕ) ≤ j then (s.choose (j - i) : R) * a ^ (s - (j - i)) else 0 := by
  induction s with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · by_cases h1 : (i : ℕ) ≤ j
      · have h2 : 0 < (j : ℕ) - i := Nat.sub_pos_of_lt (lt_of_le_of_ne h1 fun h2 => h (Fin.ext h2))
        rw [ite_eq_right h, ite_eq_left h1, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_mul]
      · rw [ite_eq_right h, ite_eq_right h1]
  | succ s ih =>
    intro i j
    have h1 : (growthBlock a l ^ (s + 1)) i j = a * (growthBlock a l ^ s) i j +
        if h : (i : ℕ) + 1 < l + 1 then (growthBlock a l ^ s) ⟨i + 1, h⟩ j else 0 := by
      rw [pow_succ', Matrix.mul_apply]
      have h2 (x : Fin (l + 1)) : growthBlock a l i x * (growthBlock a l ^ s) x j =
          (if i = x then a * (growthBlock a l ^ s) x j else 0) +
            if (i : ℕ) + 1 = x then (growthBlock a l ^ s) x j else 0 := by
        rw [growthBlock, Matrix.of_apply]
        by_cases h3 : i = x
        · subst h3
          simp
        · by_cases h4 : (i : ℕ) + 1 = x <;> simp [h3, h4]
      simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i + 1, h⟩ (fun x _ hx => ite_eq_right fun h3 =>
          hx (Fin.ext h3.symm)) (fun h3 => absurd (Finset.mem_univ _) h3), ite_eq_left rfl]
      · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h3 => h ?_
        rw [h3]
        exact x.2
    rw [h1, ih]
    by_cases h2 : (i : ℕ) ≤ j
    · rcases h2.eq_or_lt with h3 | h3
      · have h4 : (j : ℕ) - i = 0 := by lia
        have h5 : (if h : (i : ℕ) + 1 < l + 1 then (growthBlock a l ^ s) ⟨i + 1, h⟩ j else 0) =
            0 := by
          split_ifs with h
          · rw [ih, ite_eq_right (by simp; lia)]
          · rfl
        rw [h5, ite_eq_left h2, ite_eq_left h2, h4]
        simp [pow_succ']
      · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) - i = m + 1 := ⟨j - i - 1, by lia⟩
        have h4 : (i : ℕ) + 1 < l + 1 := by have := j.2; lia
        have h5 : (j : ℕ) - (i + 1) = m := by lia
        rw [dite_eq_left h4, ih, ite_eq_left h2, ite_eq_left h2, ite_eq_left (by simpa using h3),
          hm]
        simp only [h5]
        rw [Nat.choose_succ_succ, Nat.cast_add]
        rcases le_or_gt (m + 1) s with h6 | h6
        · rw [Nat.add_sub_add_right, ← Nat.sub_add_cancel (show 1 ≤ s - m by lia),
            show s - m - 1 = s - (m + 1) by lia, pow_succ']
          ring
        · rw [Nat.choose_eq_zero_of_lt h6, Nat.add_sub_add_right]
          simp
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, zero_add]
      split_ifs with h
      · rw [ih, ite_eq_right (by simp; lia)]
      · rfl

private theorem kDigitMatrixProd_const {R : Type*} [Semiring R] {r k : ℕ} (hk : 2 ≤ k)
    (J : Matrix (Fin r) (Fin r) R) (n : ℕ) :
    kDigitMatrixProd k (fun _ => J) n = J ^ (Nat.digits k n).length := by
  unfold kDigitMatrixProd
  rw [List.map_congr_left (g := fun _ => J) fun d hd =>
    dite_eq_left (Nat.digits_lt_base (by lia) hd), List.map_const', List.prod_replicate]

/-! ### Growth -/

-- For `k ≥ 2` the number of digits of `n` in base `k` has the order of `log n`.
private theorem isTheta_length_digits {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ => ((Nat.digits k n).length : ℝ)) =Θ[atTop] fun n : ℕ => Real.log n := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hbound (n : ℕ) (hn : k ≤ n) : Real.log n / Real.log k ≤ (Nat.digits k n).length ∧
      ((Nat.digits k n).length : ℝ) ≤ 2 * (Real.log n / Real.log k) := by
    have hn0 : n ≠ 0 := by lia
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [Nat.length_digits k n (by lia) hn0]
    have h1 : (Nat.log k n : ℝ) ≤ Real.log n / Real.log k := by
      rw [le_div_iff₀ hlog, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self k hn0)
    have h2 : Real.log n / Real.log k ≤ (Nat.log k n + 1 : ℕ) := by
      rw [div_le_iff₀ hlog, ← Real.log_pow]
      exact Real.log_le_log hn' (by exact_mod_cast (Nat.lt_pow_succ_log_self (by lia) n).le)
    have h3 : 1 ≤ Real.log n / Real.log k := by
      rw [le_div_iff₀ hlog, one_mul]
      exact Real.log_le_log (by linarith) (by exact_mod_cast hn)
    refine ⟨h2, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  constructor
  · refine IsBigO.of_bound (2 / Real.log k) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ n)))]
    exact (hbound n hn).2.trans_eq (by ring)
  · refine IsBigO.of_bound (Real.log k) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ n)))]
    have := (div_le_iff₀ hlog).1 (hbound n hn).1
    linarith

-- For `k ≥ 2`, `k ^ (σ s)` has the order of `n ^ σ` if `s` is the number of digits of `n` in base
-- `k`.
private theorem isTheta_pow_digits {k : ℕ} (hk : 2 ≤ k) (σ : ℝ) :
    (fun n : ℕ => ((k : ℝ) ^ σ) ^ (Nat.digits k n).length) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ σ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by lia : 1 ≤ k)
  -- `n / k ^ s` lies between `1 / k` and `1`.
  have hbound (n : ℕ) (hn : 1 ≤ n) : ∃ x : ℝ, (k : ℝ)⁻¹ ≤ x ∧ x ≤ 1 ∧
      (n : ℝ) = x * (k : ℝ) ^ (Nat.digits k n).length := by
    have hn0 : n ≠ 0 := by lia
    have hpow : (0 : ℝ) < (k : ℝ) ^ (Nat.digits k n).length := pow_pos hk0 _
    refine ⟨n / (k : ℝ) ^ (Nat.digits k n).length, ?_, ?_, (div_mul_cancel₀ _ hpow.ne').symm⟩
    · rw [le_div_iff₀ hpow, Nat.length_digits k n (by lia) hn0, pow_succ, mul_comm, mul_assoc,
        mul_inv_cancel₀ hk0.ne', mul_one]
      exact_mod_cast Nat.pow_log_le_self k hn0
    · rw [div_le_one hpow]
      exact_mod_cast (Nat.lt_base_pow_length_digits (by lia)).le
  have hx {x : ℝ} (h1 : (k : ℝ)⁻¹ ≤ x) (h2 : x ≤ 1) :
      x ^ σ ≤ (k : ℝ) ^ |σ| ∧ 1 ≤ (k : ℝ) ^ |σ| * x ^ σ := by
    have hx0 : 0 < x := (inv_pos.2 hk0).trans_le h1
    have h3 : ∀ t : ℝ, x ^ t ≤ (k : ℝ) ^ |t| := by
      intro t
      rcases le_total 0 t with ht | ht
      · exact (Real.rpow_le_one hx0.le h2 ht).trans (Real.one_le_rpow hk1 (abs_nonneg t))
      · rw [abs_of_nonpos ht, Real.rpow_neg hk0.le, ← Real.inv_rpow hk0.le]
        exact Real.rpow_le_rpow_of_nonpos (inv_pos.2 hk0) h1 ht
    refine ⟨h3 σ, ?_⟩
    have h4 := h3 (-σ)
    rw [abs_neg, Real.rpow_neg hx0.le] at h4
    exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hx0 σ)).1 h4
  have heq (n : ℕ) (hn : 1 ≤ n) : ∃ x : ℝ, (k : ℝ)⁻¹ ≤ x ∧ x ≤ 1 ∧
      (n : ℝ) ^ σ = x ^ σ * ((k : ℝ) ^ σ) ^ (Nat.digits k n).length := by
    obtain ⟨x, h1, h2, h3⟩ := hbound n hn
    refine ⟨x, h1, h2, ?_⟩
    conv_lhs => rw [h3]
    rw [Real.mul_rpow ((inv_pos.2 hk0).le.trans h1) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le, mul_comm σ]
  constructor <;> refine IsBigO.of_bound ((k : ℝ) ^ |σ|) ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn <;> obtain ⟨x, h1, h2, h3⟩ := heq n hn <;>
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), h3]
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (hx h1 h2).2
  · exact mul_le_mul_of_nonneg_right (hx h1 h2).1 (by positivity)

/-- **A regular sequence of power-logarithmic growth.** Let $k \ge 2$ and $\ell \ge 0$ be integers,
$\sigma$ a real number and $a = k^\sigma$. There is a sequence $h$ with values in the ring
$\mathbb Z[a]$ with the following properties, where $s$ is the number of digits of $n$ in base $k$,
and $s = 0$ for $n = 0$:

1. $h(n) = \binom{s}{\ell} a^{s - \ell}$ if $s \ge \ell$, and $h(n) = 0$ if $s < \ell$.
2. $h$ has the linear representation over $\mathbb Z[a]$ in which every digit has the same matrix,
   the Jordan block $J$ of size $\ell + 1$ with $a$ on the diagonal, $1$ on the first superdiagonal
   and $0$ elsewhere: $h(n)$ is the entry of $J^s$ in the first row and the last column.
3. $h$ is $k$-regular over $\mathbb Z[a]$.
4. $h(n) > 0$ for all large $n$, and $h(n) \in \Theta(n^\sigma (\log n)^\ell)$.

Source: D. Krenn and J. Shallit, "Decidability and $k$-regular sequences", Theoretical Computer
Science 907 (2022), 34–44, Remark 3.1 (not read; unverified). -/
theorem exists_isKRegularSequenceOver_isTheta {k : ℕ} (hk : 2 ≤ k) (σ : ℝ) (l : ℕ) :
    ∃ (a : Algebra.adjoin ℤ {(k : ℝ) ^ σ}) (h : ℕ → Algebra.adjoin ℤ {(k : ℝ) ^ σ}),
      (a : ℝ) = (k : ℝ) ^ σ ∧
      (∀ n, (h n : ℝ) = if (Nat.digits k n).length < l then 0 else
        ((Nat.digits k n).length.choose l : ℝ) *
          ((k : ℝ) ^ σ) ^ ((Nat.digits k n).length - l)) ∧
      ((∀ n, h n = Pi.single 0 1 ⬝ᵥ (kDigitMatrixProd k (fun _ => growthBlock a l) n *ᵥ
        Pi.single (Fin.last l) 1)) ∧
        ∀ n, h n = (growthBlock a l ^ (Nat.digits k n).length) 0 (Fin.last l)) ∧
      IsKRegularSequenceOver k h ∧ (∀ᶠ n in atTop, 0 < (h n : ℝ)) ∧
      (fun n => (h n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ σ * Real.log n ^ l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have ha0 : 0 < (k : ℝ) ^ σ := Real.rpow_pos_of_pos hk0 σ
  let a : Algebra.adjoin ℤ {(k : ℝ) ^ σ} :=
    ⟨(k : ℝ) ^ σ, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let h : ℕ → Algebra.adjoin ℤ {(k : ℝ) ^ σ} := fun n =>
    (growthBlock a l ^ (Nat.digits k n).length) 0 (Fin.last l)
  have hval (n : ℕ) : (h n : ℝ) = ((Nat.digits k n).length.choose l : ℝ) *
      ((k : ℝ) ^ σ) ^ ((Nat.digits k n).length - l) := by
    simp only [h, growthBlock_pow, Fin.val_zero, Nat.zero_le, ite_true, Fin.val_last, Nat.sub_zero]
    simp [a]
  have hrep (n : ℕ) : h n = Pi.single 0 1 ⬝ᵥ (kDigitMatrixProd k (fun _ => growthBlock a l) n *ᵥ
      Pi.single (Fin.last l) 1) := by
    rw [kDigitMatrixProd_const hk, single_one_dotProduct, mulVec_single_one]
    rfl
  have hnoeth : IsNoetherianRing (Algebra.adjoin ℤ {(k : ℝ) ^ σ}) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
  have hlen : Tendsto (fun n => (Nat.digits k n).length) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨k ^ b, fun n hn => ?_⟩
    by_contra hcon
    exact (Nat.lt_base_pow_length_digits (by lia)).not_ge
      ((Nat.pow_le_pow_right (by lia) (not_le.1 hcon).le).trans hn)
  refine ⟨a, h, rfl, fun n => ?_, ⟨hrep, fun _ => rfl⟩,
    HasKLinearRepresentation.isKRegularSequenceOver ⟨hk, _, _, _, _, hrep⟩, ?_, ?_⟩
  · rw [hval]
    split_ifs with h1
    · rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_mul]
    · rfl
  · filter_upwards [hlen.eventually_ge_atTop l] with n hn
    rw [hval]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hn) (pow_pos ha0 _)
  · have h1 := ((isTheta_choose l).comp_tendsto hlen).trans ((isTheta_length_digits hk).pow l)
    have h2 : (fun n : ℕ => ((k : ℝ) ^ σ) ^ ((Nat.digits k n).length - l)) =Θ[atTop]
        fun n : ℕ => (n : ℝ) ^ σ := by
      have h3 : (fun n : ℕ => ((k : ℝ) ^ σ) ^ ((Nat.digits k n).length - l)) =ᶠ[atTop]
          fun n : ℕ => (((k : ℝ) ^ σ) ^ l)⁻¹ * ((k : ℝ) ^ σ) ^ (Nat.digits k n).length := by
        filter_upwards [hlen.eventually_ge_atTop l] with n hn
        rw [pow_sub₀ _ ha0.ne' hn, mul_comm]
      exact h3.trans_isTheta
        ((isTheta_pow_digits hk σ).const_mul_left (inv_ne_zero (pow_pos ha0 l).ne'))
    have h4 : (fun n => (h n : ℝ)) =ᶠ[atTop] fun n => ((Nat.digits k n).length.choose l : ℝ) *
        ((k : ℝ) ^ σ) ^ ((Nat.digits k n).length - l) := Eventually.of_forall hval
    have h5 : (fun n : ℕ => Real.log n ^ l * (n : ℝ) ^ σ) =ᶠ[atTop]
        fun n : ℕ => (n : ℝ) ^ σ * Real.log n ^ l := Eventually.of_forall fun n => mul_comm _ _
    exact (h4.trans_isTheta (h1.mul h2)).trans_eventuallyEq h5

end MetaMathlibExt
