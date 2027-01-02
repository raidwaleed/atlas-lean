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
# Gauss summation specialized to Frisch's binomial identity
-/

open Finset Filter Topology

namespace MetaMathlibExt

section

private theorem ascPochhammer_eval_eq_prod (s : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval s = ∏ j ∈ Finset.range k, (s + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- For every real `s`, with `(s)ₖ` the rising factorial, `(s)ₖ / (k ^ (s - 1) * k!)` tends to
`(Γ(s))⁻¹` as `k → ∞`, by Euler's limit formula for the Gamma function. At the poles of `Γ`, where
Lean sets `Γ(s) = 0` and `0⁻¹ = 0`, the limit is `0`. -/
private theorem tendsto_ascPochhammer (s : ℝ) :
    Tendsto (fun k : ℕ => (ascPochhammer ℝ k).eval s / ((k : ℝ) ^ (s - 1) * k.factorial)) atTop
      (𝓝 (Real.Gamma s)⁻¹) := by
  by_cases h : Real.Gamma s = 0
  · obtain ⟨m, rfl⟩ := (Real.Gamma_eq_zero_iff s).1 h
    rw [h, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with k hk
    rw [(ascPochhammer_eval_eq_zero_iff k _).2 ⟨m, hk, (neg_neg _).symm⟩, zero_div]
  · have h1 := ((Real.GammaSeq_tendsto_Gamma s).inv₀ h).mul (tendsto_natCast_div_add_atTop s)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_gt_atTop (-s)]
      with k hk hks
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have : (k : ℝ) + s ≠ 0 := by linarith
    rw [Real.GammaSeq, ← ascPochhammer_eval_eq_prod, ascPochhammer_succ_eval,
      Real.rpow_sub_one hk'.ne']
    field_simp
    rw [add_comm s]

/-- For real `A`, `β` and `C > 0`, the `k`-th coefficient of `₂F₁(A, β; C; ·)` is
`O(k ^ (A + β - C - 1))` as `k → ∞`. -/
private theorem coeff_isBigO {A C : ℝ} (hC : 0 < C) (β : ℝ) :
    ordinaryHypergeometricCoefficient A β C =O[atTop]
      fun k : ℕ => (k : ℝ) ^ (A + β - C - 1) := by
  have hlim := ((tendsto_ascPochhammer A).mul (tendsto_ascPochhammer β)).div
    (tendsto_ascPochhammer C) (inv_ne_zero (Real.Gamma_pos_of_pos hC).ne')
  refine ((hlim.isBigO_one ℝ).mul (Asymptotics.isBigO_refl
    (fun k : ℕ => (k : ℝ) ^ (A + β - C - 1)) atTop)).congr' ?_ (by simp)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [show A + β - C - 1 = (A - 1) + (β - 1) - (C - 1) by ring, Real.rpow_sub hk',
    Real.rpow_add hk', ordinaryHypergeometricCoefficient]
  simp only [Pi.div_apply]
  field_simp

/-- For `C > 0` and real `c`, `β`, a contiguous relation between the coefficients of
`₂F₁(C - c, β + 1; C; ·)` and `₂F₁(C - c, β; C; ·)`, summed over `k ≤ K`. The sum telescopes to
minus the `K`-th coefficient of `₂F₁(C - c, β + 1; C; ·)` times `C - c + K`. -/
private theorem sum_contiguous {C : ℝ} (hC : 0 < C) (c β : ℝ) (K : ℕ) :
    ∑ k ∈ range (K + 1),
        ((c - β - 1) * ordinaryHypergeometricCoefficient (C - c) (β + 1) C k -
          (C - β - 1) * ordinaryHypergeometricCoefficient (C - c) β C k) =
      -(ordinaryHypergeometricCoefficient (C - c) (β + 1) C K * (C - c + K)) := by
  induction K with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ K ih =>
    have hleft : (ascPochhammer ℝ (K + 1)).eval β = β * (ascPochhammer ℝ K).eval (β + 1) := by
      simp [ascPochhammer_succ_left]
    rw [sum_range_succ, ih]
    simp only [ordinaryHypergeometricCoefficient, hleft]
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- For real `C > 0`, real `c` and a natural number `β < c`, the coefficients of
`₂F₁(C - c, β; C; ·)` sum to `Γ(c - β) Γ(C) / (Γ(c) Γ(C - β))`, by induction on `β`. At the poles of
`Γ`, Lean sets `Γ = 0`, and division by `0` gives `0`. -/
private theorem hasSum_coeff {C : ℝ} (hC : 0 < C) (c : ℝ) (β : ℕ) (hβ : (β : ℝ) < c) :
    HasSum (ordinaryHypergeometricCoefficient (C - c) β C)
      (Real.Gamma (c - β) * Real.Gamma C / (Real.Gamma c * Real.Gamma (C - β))) := by
  induction β with
  | zero =>
    rw [Nat.cast_zero, sub_zero, sub_zero, div_self (mul_pos (Real.Gamma_pos_of_pos
      (by simpa using hβ)) (Real.Gamma_pos_of_pos hC)).ne']
    have h := hasSum_single (f := ordinaryHypergeometricCoefficient (C - c) 0 C) 0
      fun k hk => by simp [hk]
    rwa [show ordinaryHypergeometricCoefficient (C - c) 0 C 0 = 1 by
      simp [ordinaryHypergeometricCoefficient]] at h
  | succ β ih =>
    push_cast at hβ ⊢
    have hS := ih (by linarith)
    have hS' : Summable (ordinaryHypergeometricCoefficient (C - c) (β + 1) C) :=
      summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by linarith)) (coeff_isBigO hC _)
    have hlim : Tendsto (fun k : ℕ =>
        -(ordinaryHypergeometricCoefficient (C - c) (β + 1) C k * (C - c + k))) atTop (𝓝 0) := by
      have h1 : (fun k : ℕ => C - c + k) =O[atTop] fun k : ℕ => (k : ℝ) :=
        (Asymptotics.isLittleO_const_id_atTop _ |>.comp_tendsto
          tendsto_natCast_atTop_atTop).isBigO.add (Asymptotics.isBigO_refl _ _)
      have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(c - (β + 1)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      rw [← neg_zero]
      refine (((coeff_isBigO hC (β + 1)).mul h1).trans_tendsto (h2.congr' ?_)).neg
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [← Real.rpow_add_one (Nat.cast_ne_zero.2 hk.ne')]
      ring_nf
    have h0 := tendsto_nhds_unique (((hS'.hasSum.mul_left (c - β - 1)).sub
      (hS.mul_left (C - β - 1))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      (hlim.congr fun K => (sum_contiguous hC c β K).symm)
    have hc : 0 < c - β - 1 := by linarith
    have hΓ : (Real.Gamma (C - β - 1))⁻¹ = (C - β - 1) * (Real.Gamma (C - β))⁻¹ := by
      rcases eq_or_ne (C - β - 1) 0 with h | h
      · rw [h, Real.Gamma_zero, inv_zero, zero_mul]
      · rw [show C - β = C - β - 1 + 1 by ring, Real.Gamma_add_one h, add_sub_cancel_right,
          mul_inv, mul_inv_cancel_left₀ h]
    convert hS'.hasSum using 1
    rw [← sub_sub, ← sub_sub, div_eq_mul_inv, mul_inv, hΓ]
    have h1 := Real.Gamma_add_one hc.ne'
    rw [sub_add_cancel] at h1
    rw [h1, div_eq_mul_inv, mul_inv] at h0
    apply mul_left_cancel₀ hc.ne'
    linear_combination -h0

set_option linter.unusedVariables false in
/-- **Gauss summation at Frisch's specialization.** Let $n \ge 1$ be an integer and let $b$ and
$c$ be real numbers with $c > n$ and $b > -1$. Then
$$
{}_2F_1(1 + b - c, n; b + 1; 1) =
  \frac{\Gamma(c - n)\,\Gamma(b + 1)}{\Gamma(c)\,\Gamma(b - n + 1)},
$$
where ${}_2F_1(\alpha, \beta; \gamma; 1) =
\sum_{k \ge 0} \frac{(\alpha)_k (\beta)_k}{(\gamma)_k\, k!}$ and $(x)_k$ is the rising factorial.

The Gamma function is taken to be $0$ at its poles and division by $0$ gives $0$, so the right
side is $0$ when $b - n + 1$ is a nonpositive integer.

Source: Ulrich Abel, "A Short Proof of the Binomial Identities of Frisch and
Klamkin," Journal of Integer Sequences 23 (2020), Article 20.7.1, displayed
Frisch specialization at source lines 200-205 of the official TeX
`https://cs.uwaterloo.ca/journals/JIS/VOL23/Abel/abel12.tex`.

Proves `Wanted` entry `gauss_hypergeometric_summation_frisch`.
-/
theorem gauss_hypergeometric_summation_frisch (n : ℕ) (hn : 1 ≤ n) (b c : ℝ)
    (hcn : (n : ℝ) < c) (hb : -1 < b) :
    ordinaryHypergeometric (1 + b - c) (n : ℝ) (b + 1) (1 : ℝ) =
      Real.Gamma (c - n) * Real.Gamma (b + 1) /
        (Real.Gamma c * Real.Gamma (b - n + 1)) := by
  have h := (hasSum_coeff (show 0 < b + 1 by linarith) c n hcn).tsum_eq
  rw [show b + 1 - c = 1 + b - c by ring, show b + 1 - (n : ℝ) = b - n + 1 by ring] at h
  rw [ordinaryHypergeometric_eq_tsum, ← h]
  exact tsum_congr fun k => by simp

end
end MetaMathlibExt
