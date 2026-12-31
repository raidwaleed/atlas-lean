/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gauss hypergeometric summation of Klamkin

The first Gamma quotient from U. Abel, "A Short Proof of the Binomial
Identities of Frisch and Klamkin," _Journal of Integer Sequences_ 23 (2020),
Article 20.7.1: `₂F₁(n, b + 1; b - a; 1)` equals a quotient of Gamma values.
-/

open Filter Topology

namespace MetaMathlibExt

section

/-- A rising factorial `(x)_k` is nonzero whenever `x + i ≠ 0` for every natural number `i`. -/
private lemma poch_eval_ne_zero {x : ℝ} (h : ∀ i : ℕ, x + (i : ℝ) ≠ 0) (k : ℕ) :
    Polynomial.eval x (ascPochhammer ℝ k) ≠ 0 := by
  intro hz
  obtain ⟨i, _, hi⟩ := (ascPochhammer_eval_eq_zero_iff k x).mp hz
  exact h i (by rw [hi, add_neg_cancel])

/-- The Gamma function is nonzero at `x` whenever `x + i ≠ 0` for every natural number `i`. -/
private lemma gamma_ne_zero {x : ℝ} (h : ∀ i : ℕ, x + (i : ℝ) ≠ 0) : Real.Gamma x ≠ 0 :=
  Real.Gamma_ne_zero fun i hi => h i (by rw [hi, neg_add_cancel])

/-- The product `x (x + 1) ⋯ (x + k - 1)` is the rising factorial `(x)_k`. -/
private lemma prod_range_add_eq_poch (x : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (x + (j : ℝ)) = Polynomial.eval x (ascPochhammer ℝ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]

/-- If `x + i ≠ 0` for every natural number `i`, then `(x)_k / (k ^ (x - 1) * k!)` tends to
`1 / Γ(x)` as `k → ∞`: Euler's limit for the Gamma function. -/
private lemma tendsto_poch {x : ℝ} (h : ∀ i : ℕ, x + (i : ℝ) ≠ 0) :
    Tendsto (fun k : ℕ =>
      Polynomial.eval x (ascPochhammer ℝ k) / ((k : ℝ) ^ (x - 1) * k.factorial))
      atTop (𝓝 (Real.Gamma x)⁻¹) := by
  have hlim := ((Real.GammaSeq_tendsto_Gamma x).inv₀ (gamma_ne_zero h)).mul
    (tendsto_natCast_div_add_atTop x)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkx := (Real.rpow_pos_of_pos hk' x).ne'
  have hxk := h k
  rw [Real.GammaSeq, prod_range_add_eq_poch, ascPochhammer_succ_eval, Real.rpow_sub hk',
    Real.rpow_one, add_comm (k : ℝ) x]
  field_simp

/-- If none of `α`, `β`, `γ` is a nonpositive integer, then the `k`-th coefficient of
`₂F₁(α, β; γ)` is `O(k ^ (α + β - γ - 1))` as `k → ∞`. -/
private lemma coeff_isBigO {α β γ : ℝ} (hα : ∀ i : ℕ, α + (i : ℝ) ≠ 0)
    (hβ : ∀ i : ℕ, β + (i : ℝ) ≠ 0) (hγ : ∀ i : ℕ, γ + (i : ℝ) ≠ 0) :
    ordinaryHypergeometricCoefficient α β γ =O[atTop]
      fun k : ℕ => (k : ℝ) ^ (α + β - γ - 1) := by
  have hlim := ((tendsto_poch hα).mul (tendsto_poch hβ)).div (tendsto_poch hγ)
    (inv_ne_zero (gamma_ne_zero hγ))
  refine ((hlim.isBigO_one ℝ).mul (Asymptotics.isBigO_refl
    (fun k : ℕ => (k : ℝ) ^ (α + β - γ - 1)) atTop)).congr' ?_ (by simp)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hγk := poch_eval_ne_zero hγ k
  have hα' := (Real.rpow_pos_of_pos hk' (α - 1)).ne'
  have hβ' := (Real.rpow_pos_of_pos hk' (β - 1)).ne'
  have hγ' := (Real.rpow_pos_of_pos hk' (γ - 1)).ne'
  rw [show α + β - γ - 1 = (α - 1) + (β - 1) - (γ - 1) by ring, Real.rpow_sub hk',
    Real.rpow_add hk', ordinaryHypergeometricCoefficient]
  simp only [Pi.div_apply]
  field_simp

/-- If `γ` is not a nonpositive integer, the partial sums over `k ≤ K` of the coefficients of
`₂F₁(α + 1, β; γ)` and `₂F₁(α, β; γ)` satisfy a contiguous relation whose only boundary term is
the last coefficient of `₂F₁(α + 1, β; γ)` times `-(β + K)`. -/
private lemma sum_coeff_contiguous {γ : ℝ} (hγ : ∀ i : ℕ, γ + (i : ℝ) ≠ 0) (α β : ℝ) (K : ℕ) :
    (γ - α - 1 - β) *
          ∑ k ∈ Finset.range (K + 1), ordinaryHypergeometricCoefficient (α + 1) β γ k -
        (γ - α - 1) * ∑ k ∈ Finset.range (K + 1), ordinaryHypergeometricCoefficient α β γ k =
      -((β + K) * ordinaryHypergeometricCoefficient (α + 1) β γ K) := by
  induction K with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ K ih =>
    have hleft : Polynomial.eval α (ascPochhammer ℝ (K + 1)) =
        α * Polynomial.eval (α + 1) (ascPochhammer ℝ K) := by
      simp [ascPochhammer_succ_left]
    have hγK := poch_eval_ne_zero hγ K
    have hγK' := hγ K
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (K + 1), mul_add, mul_add, add_sub_add_comm,
      ih]
    simp only [ordinaryHypergeometricCoefficient, hleft]
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Gauss's summation** with a natural upper parameter `m`: if neither `β` nor `γ` is a
nonpositive integer and `m < γ - β`, then the coefficients of `₂F₁(m, β; γ)` have sum
`Γ(γ - β - m) Γ(γ) / (Γ(γ - m) Γ(γ - β))`. The proof is by induction on `m`. -/
private lemma hasSum_coeff {β γ : ℝ} (hβ : ∀ i : ℕ, β + (i : ℝ) ≠ 0)
    (hγ : ∀ i : ℕ, γ + (i : ℝ) ≠ 0) (m : ℕ) (hm : m < γ - β) :
    HasSum (ordinaryHypergeometricCoefficient (m : ℝ) β γ)
      (Real.Gamma (γ - β - m) * Real.Gamma γ / (Real.Gamma (γ - m) * Real.Gamma (γ - β))) := by
  induction m with
  | zero =>
    have hpos := Real.Gamma_pos_of_pos (s := γ - β) (by simpa using hm)
    rw [Nat.cast_zero, sub_zero, sub_zero, mul_comm,
      div_self (mul_ne_zero (gamma_ne_zero hγ) hpos.ne')]
    have h := hasSum_single (f := ordinaryHypergeometricCoefficient 0 β γ) 0
      fun k hk => by simp [hk]
    rwa [show ordinaryHypergeometricCoefficient 0 β γ 0 = 1 by
      simp [ordinaryHypergeometricCoefficient]] at h
  | succ m ih =>
    push_cast at hm ⊢
    have hS := ih (by linarith)
    have hO := coeff_isBigO (α := (m : ℝ) + 1) (fun i => by positivity) hβ hγ
    have hS' := (summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith)) hO).hasSum
    have hlim : Tendsto (fun K : ℕ =>
        -((β + K) * ordinaryHypergeometricCoefficient ((m : ℝ) + 1) β γ K)) atTop (𝓝 0) := by
      have h1 : (fun K : ℕ => β + K) =O[atTop] fun K : ℕ => (K : ℝ) :=
        ((Asymptotics.isLittleO_const_id_atTop β).comp_tendsto
          tendsto_natCast_atTop_atTop).add_isBigO (Asymptotics.isBigO_refl _ _)
      have h2 : Tendsto (fun K : ℕ => (K : ℝ) ^ (-(γ - β - (m + 1)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      rw [← neg_zero]
      refine ((h1.mul hO).trans_tendsto (h2.congr' ?_)).neg
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [mul_comm, ← Real.rpow_add_one (Nat.cast_ne_zero.mpr hK.ne')]
      ring_nf
    have hrec := tendsto_nhds_unique (((hS'.tendsto_sum_nat.const_mul (γ - m - 1 - β)).sub
      (hS.tendsto_sum_nat.const_mul (γ - m - 1))).comp (tendsto_add_atTop_nat 1))
      (hlim.congr fun K => (sum_coeff_contiguous hγ m β K).symm)
    have hpos : 0 < γ - β - (m + 1) := by linarith
    have hnum := Real.Gamma_add_one hpos.ne'
    rw [show γ - β - (m + 1) + 1 = γ - β - m by ring] at hnum
    have hden : (Real.Gamma (γ - (m + 1)))⁻¹ = (γ - m - 1) * (Real.Gamma (γ - m))⁻¹ := by
      rcases eq_or_ne (γ - (m + 1)) 0 with h | h
      · simp [sub_sub, h]
      · rw [show γ - m = γ - (m + 1) + 1 by ring, Real.Gamma_add_one h, add_sub_cancel_right,
          mul_inv, mul_inv_cancel_left₀ h]
    convert hS' using 1
    rw [hnum, div_eq_mul_inv, mul_inv] at hrec
    rw [div_eq_mul_inv, mul_inv, hden]
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -hrec

/-- Gauss's summation at `β = b + 1` and `γ = b - a`: if neither `-b` nor `a - b + 1` is a
nonnegative integer and `a + 1 + n < 0`, then the coefficients of `₂F₁(n, b + 1; b - a)` have sum
`Γ(-a - n - 1) Γ(b - a) / (Γ(b - a - n) Γ(-a - 1))`. -/
private lemma hasSum_coeff_klamkin (n : ℕ) (a b : ℝ)
    (hb : ∀ k : ℕ, -b ≠ (k : ℝ))
    (hconv : a + 1 + n < 0)
    (hadmissible : ∀ k : ℕ, a - b + 1 ≠ (k : ℝ)) :
    HasSum (ordinaryHypergeometricCoefficient (n : ℝ) (b + 1) (b - a))
      (Real.Gamma (-a - n - 1) * Real.Gamma (b - a) /
        (Real.Gamma (b - a - n) * Real.Gamma (-a - 1))) := by
  have h := hasSum_coeff (β := b + 1) (γ := b - a)
    (fun i hi => hb (i + 1) (by push_cast; linarith))
    (fun i hi => hadmissible (i + 1) (by push_cast; linarith)) n (by linarith)
  rwa [show b - a - (b + 1) = -a - 1 by ring, sub_right_comm (-a)] at h

/-- At `x = 1`, the hypergeometric function `₂F₁(α, β; γ; 1)` equals the `tsum`
`∑' k, ordinaryHypergeometricCoefficient α β γ k` of its coefficients. -/
private lemma ordinaryHypergeometric_one_eq_tsum (α β γ : ℝ) :
    ordinaryHypergeometric α β γ (1 : ℝ) =
      ∑' k, ordinaryHypergeometricCoefficient α β γ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  exact tsum_congr (fun k => by simp)

set_option linter.unusedVariables false in
/--
**Klamkin's Gauss summation.** Let $n \ge 1$ be an integer and let $a$ and $b$ be real numbers
such that $-a$ and $-b$ are not nonnegative integers, $a + 1 + n < 0$, and $a - b + 1$ is not a
nonnegative integer. Then
$$
{}_2F_1(n, b + 1; b - a; 1) =
  \frac{\Gamma(-a - n - 1)\,\Gamma(b - a)}{\Gamma(b - a - n)\,\Gamma(-a - 1)},
$$
where ${}_2F_1(\alpha, \beta; \gamma; 1) =
\sum_{k \ge 0} \frac{(\alpha)_k (\beta)_k}{(\gamma)_k\, k!}$ and $(x)_k$ is the rising factorial.

The condition $a + 1 + n < 0$ makes the series converge. The Gamma function is taken to be $0$
at its poles and division by $0$ gives $0$, so the right side is $0$ when $b - a - n$ is a
nonpositive integer.

Source: U. Abel, "A Short Proof of the Binomial Identities of Frisch and
Klamkin," _Journal of Integer Sequences_ 23 (2020), Article 20.7.1.

Proves `Wanted` entry `gauss_hypergeometric_summation_klamkin`.
-/
theorem gauss_hypergeometric_summation_klamkin (n : ℕ) (a b : ℝ)
    (ha : ∀ k : ℕ, -a ≠ (k : ℝ))
    (hb : ∀ k : ℕ, -b ≠ (k : ℝ))
    (hn : 1 ≤ n)
    (hconv : a + 1 + n < 0)
    (hadmissible : ∀ k : ℕ, a - b + 1 ≠ (k : ℝ)) :
    ordinaryHypergeometric (n : ℝ) (b + 1) (b - a) (1 : ℝ) =
      Real.Gamma (-a - n - 1) * Real.Gamma (b - a) /
        (Real.Gamma (b - a - n) * Real.Gamma (-a - 1)) := by
  rw [ordinaryHypergeometric_one_eq_tsum]
  exact (hasSum_coeff_klamkin n a b hb hconv hadmissible).tsum_eq

/--
**Klamkin's Gauss summation as a convergent series.** Let $n \ge 1$ be an integer and let $a$
and $b$ be real numbers such that $-a$ and $-b$ are not nonnegative integers, $a + 1 + n < 0$,
and $a - b + 1$ is not a nonnegative integer. Then the series
$$
\sum_{k \ge 0} \frac{(n)_k\,(b + 1)_k}{(b - a)_k\, k!}
$$
converges absolutely, with sum
$$
\frac{\Gamma(-a - n - 1)\,\Gamma(b - a)}{\Gamma(b - a - n)\,\Gamma(-a - 1)},
$$
where $(x)_k = x(x + 1) \cdots (x + k - 1)$ is the rising factorial.

The Gamma function is taken to be $0$ at its poles and division by $0$ gives $0$, so this sum is
$0$ when $b - a - n$ is a nonpositive integer.
-/
theorem hasSum_ordinaryHypergeometricCoefficient_klamkin (n : ℕ) (a b : ℝ)
    (ha : ∀ k : ℕ, -a ≠ (k : ℝ))
    (hb : ∀ k : ℕ, -b ≠ (k : ℝ))
    (hn : 1 ≤ n)
    (hconv : a + 1 + n < 0)
    (hadmissible : ∀ k : ℕ, a - b + 1 ≠ (k : ℝ)) :
    HasSum (fun k => ordinaryHypergeometricCoefficient (n : ℝ) (b + 1) (b - a) k)
      (Real.Gamma (-a - n - 1) * Real.Gamma (b - a) /
        (Real.Gamma (b - a - n) * Real.Gamma (-a - 1))) := by
  have h := (hasSum_coeff_klamkin n a b hb hconv hadmissible).summable.hasSum
  rwa [← ordinaryHypergeometric_one_eq_tsum,
    gauss_hypergeometric_summation_klamkin n a b ha hb hn hconv hadmissible] at h

end
end MetaMathlibExt
