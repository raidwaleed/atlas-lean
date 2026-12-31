/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Shifted central binomial transform of a polynomial identity

The theorem `MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'` proves the
dual shifted transform by substituting the negative reciprocal of the squared half-angle
cosine in a polynomial identity and integrating the resulting mixed half-angle powers.
The real-part hypotheses ensure integrability of every summand.

## Main results

* `MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'`

## References

Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and
Related Sums*, INTEGERS 26 (2026), Article A19 (preprint arXiv:2412.00040, whose
Theorems 1-26 carry the same statements under a different numbering).
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset MeasureTheory

/-- **Shifted central binomial transform of a polynomial identity, dual form.** Let
$s, n, m, r$ be natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and
$p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$, and
let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re}(2(u-p(j))+v) > -1$ for $s \le j \le n$ and
$\operatorname{Re}(2(u-q(j))+v) > -1$ for $m \le j \le r$. Then

$$
\sum_{k=m}^{r} (-1)^{q(k)} g(k)\, 2^{2q(k)} \binom{2(u-q(k))+v}{(2(u-q(k))+v)/2}
\binom{u-q(k)+v}{v/2}^{-1}
= \binom{v}{v/2}^{-1} \sum_{k=s}^{n} (-1)^{p(k)} f(k) \binom{2(u-p(k))+v}{(2(u-p(k))+v)/2}
\binom{2p(k)+v}{(2p(k)+v)/2} \binom{u+v}{(2p(k)+v)/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 8 (`integers-2026-A19-thm-8`). -/
public theorem sum_gammaBinom_shift_of_binomial_poly_identity' (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc m r,
        (-1) ^ q k * g k * 2 ^ (2 * q k) *
          gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          (gammaBinom (u - q k + v) (v / 2))⁻¹ =
      (gammaBinom v (v / 2))⁻¹ *
        ∑ k ∈ Icc s n,
          (-1) ^ p k * f k * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
            gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
            (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹
    := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let L (k : ℕ) (x : ℝ) :=
    (-1 : ℂ) ^ p k * f k * (C x ^ (2 * (u - p k) + v) * S x ^ (2 * p k + v))
  let R (k : ℕ) (x : ℝ) :=
    (-1 : ℂ) ^ q k * g k * (C x ^ (2 * (u - q k) + v) * S x ^ v)
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : (2 : ℂ) ^ (-2 * u - 2 * v) * Real.pi ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl htwo)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hshift (j : ℕ) : -1 < (2 * (j : ℂ) + v).re := by
    norm_num [add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL (k : ℕ) (hk : k ∈ Icc s n) : IntervalIntegrable (L k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk)
      (hshift (p k))).const_mul _
  have hR (k : ℕ) (hk : k ∈ Icc m r) : IntervalIntegrable (R k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hq k hk) hv).const_mul _
  -- At `t = -(cos (x / 2) ^ 2)⁻¹` the polynomial identity becomes `∑ L k x = ∑ R k x`.
  have hpoint : Set.EqOn (fun x => ∑ k ∈ Icc s n, L k x) (fun x => ∑ k ∈ Icc m r, R k x)
      (Set.Ioo 0 Real.pi) := by
    rintro x ⟨hx₀, hxπ⟩
    have hC : C x ≠ 0 := ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    have hS : S x ≠ 0 := ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hsq : C x ^ 2 + S x ^ 2 = 1 := by
      dsimp only [C, S]
      exact_mod_cast Real.cos_sq_add_sin_sq (x / 2)
    have hbase : 1 + -1 * (C x ^ 2)⁻¹ = -1 * S x ^ 2 * (C x ^ 2)⁻¹ := by
      field_simp
      linear_combination hsq
    have hcos (j : ℕ) :
        C x ^ (2 * (u - j) + v) = C x ^ (2 * u + v) * ((C x ^ 2)⁻¹) ^ j := by
      rw [show 2 * (u - (j : ℂ)) + v = 2 * u + v - ((2 * j : ℕ) : ℂ) by push_cast; ring,
        cpow_sub _ _ hC, cpow_natCast, pow_mul, inv_pow, div_eq_mul_inv]
    have hsin (j : ℕ) : S x ^ (2 * j + v) = (S x ^ 2) ^ j * S x ^ v := by
      rw [cpow_add _ _ hS, ← pow_mul, ← cpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have h := congrArg (C x ^ (2 * u + v) * S x ^ v * ·) (hP (-1 * (C x ^ 2)⁻¹))
    simp only [hbase, mul_sum, mul_pow] at h
    refine (sum_congr rfl fun k _ => ?_).trans (h.trans (sum_congr rfl fun k _ => ?_))
    · simp only [L, hcos, hsin]
      ring
    · simp only [R, hcos]
      ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpoint
  rw [intervalIntegral.integral_finsetSum hL, intervalIntegral.integral_finsetSum hR] at hI
  have hsymm (a b : ℂ) : gammaBinom a b = gammaBinom a (a - b) := by
    rw [gammaBinom, gammaBinom, sub_sub_cancel, mul_comm (Gamma _)]
  have hvΓ : gammaBinom v (v / 2) ≠ 0 := by
    have hn : Gamma (v / 2 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [add_re, div_ofNat_re, one_re]
      linarith)
    rw [gammaBinom, show v - v / 2 = v / 2 by ring]
    refine div_ne_zero (Gamma_ne_zero_of_re_pos ?_) (mul_ne_zero hn hn)
    rw [add_re, one_re]
    linarith
  -- Clear the two nonzero constants; each side is then the sum of the evaluated integrals.
  refine (eq_inv_mul_iff_mul_eq₀ hvΓ).mpr (mul_left_cancel₀ hc ?_)
  simp only [mul_sum]
  refine (sum_congr rfl fun k hk => ?_).trans (hI.symm.trans (sum_congr rfl fun k hk => ?_))
  · dsimp only [R, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hq k hk) hv,
      show -(2 * (u - (q k : ℂ)) + v) - v =
        (-2 * u - 2 * v) + ((2 * q k : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ htwo, cpow_natCast,
      show (2 * (u - (q k : ℂ)) + v + v) / 2 = u - q k + v by ring,
      hsymm (u - q k + v) (v / 2),
      show u - (q k : ℂ) + v - v / 2 = (2 * (u - q k) + v) / 2 by ring]
    ring
  · dsimp only [L, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk) (hshift (p k)),
      show -(2 * (u - (p k : ℂ)) + v) - (2 * p k + v) = -2 * u - 2 * v by ring,
      show (2 * (u - (p k : ℂ)) + v + (2 * p k + v)) / 2 = u + v by ring,
      hsymm (u + v) ((2 * p k + v) / 2),
      show u + v - (2 * (p k : ℂ) + v) / 2 = (2 * (u - p k) + v) / 2 by ring]
    ring

end

end MetaMathlibExt
