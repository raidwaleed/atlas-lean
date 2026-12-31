/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 8, Entry 14(v)

Closed form for ∫₀ˣ 1/(1+u⁵) du via log and arctan terms.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch8

namespace Entry14VIntegral5

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory

noncomputable section

def chapter8Entry14A (n : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, 1 / (1 + u ^ n)

/-- Let `k b t Q : ℝ` with `4 + t * b ≠ 0`, `Q ≠ 0` and
`(4 + t * b) ^ 2 + t ^ 2 * k ^ 2 = 16 * Q`. Then the map
`u ↦ (1 / 10) * k * arctan (u * k / (4 + u * b))` has derivative `k ^ 2 / (40 * Q)` at `t`. -/
private lemma hasDerivAt_arctan_piece (k b t Q : ℝ) (hd : 4 + t * b ≠ 0) (hQ : Q ≠ 0)
    (hkQ : (4 + t * b) ^ 2 + t ^ 2 * k ^ 2 = 16 * Q) :
    HasDerivAt (fun u : ℝ => (1 / 10 : ℝ) * k * Real.arctan (u * k / (4 + u * b)))
      (k ^ 2 / (40 * Q)) t := by
  have hdiv : HasDerivAt (fun u : ℝ => u * k / (4 + u * b))
      ((1 * k * (4 + t * b) - t * k * (1 * b)) / (4 + t * b) ^ 2) t :=
    ((hasDerivAt_id' t).mul_const k).div (((hasDerivAt_id' t).mul_const b).const_add 4) hd
  have h1 : 1 + (t * k / (4 + t * b)) ^ 2 = 16 * Q / (4 + t * b) ^ 2 := by
    rw [← hkQ]
    field_simp
  convert hdiv.arctan.const_mul ((1 / 10 : ℝ) * k) using 1
  rw [h1]
  field_simp
  ring

/-- Let `f g : ℝ → ℝ` have derivatives `a` and `b` at `t : ℝ`, with `f t ≠ 0` and `g t ≠ 0`. Then
`u ↦ log (f u / g u)` has derivative `a / f t - b / g t` at `t`. -/
private lemma hasDerivAt_log_ratio {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hf0 : f t ≠ 0) (hg0 : g t ≠ 0) :
    HasDerivAt (fun u => Real.log (f u / g u)) (a / f t - b / g t) t := by
  convert (hf.div hg hg0).log (div_ne_zero hf0 hg0) using 1
  rw [Pi.div_apply]
  field_simp

/-- **Ramanujan's closed form for $\int_0^x du/(1 + u^5)$ (Chapter 8, Entry 14(v)).** Let $x$ be
a real number with $-1 < x < 4/(\sqrt5 + 1)$, and put $c_\pm = \sqrt{10 \pm 2\sqrt5}$ and
$$Q(x) = \frac{1 + \tfrac12 x(\sqrt5 - 1) + x^2}{1 - \tfrac12 x(\sqrt5 + 1) + x^2}.$$
Then $u \mapsto 1/(1 + u^5)$ is integrable on the interval between $0$ and $x$,
$(1 + x)^5/(1 + x^5) > 0$, $Q(x) > 0$, $4 + x(\sqrt5 - 1) \ne 0$, $4 - x(\sqrt5 + 1) \ne 0$, and
$$\int_0^x \frac{du}{1 + u^5} = \frac{1}{20} \log \frac{(1 + x)^5}{1 + x^5} +
\frac{1}{4\sqrt5} \log Q(x) + \frac{c_+}{10} \arctan \frac{c_+ x}{4 + x(\sqrt5 - 1)} +
\frac{c_-}{10} \arctan \frac{c_- x}{4 - x(\sqrt5 + 1)}.$$

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 8,
Entry 14(v), pp. 189–191.
Proves `Wanted` entry `ramanujan_part1_ch8_entry14_v_integral5`.
-/
theorem ramanujan_part1_ch8_entry14_v_integral5 (x : ℝ) (hxLower : -1 < x)
    (hxUpper : x < 4 / (Real.sqrt 5 + 1)) :
    IntervalIntegrable (fun u : ℝ => 1 / (1 + u ^ (5 : ℕ))) volume 0 x ∧
      0 < (1 + x) ^ 5 / (1 + x ^ 5) ∧
      0 <
        (1 + (1 / 2 : ℝ) * x * (Real.sqrt 5 - 1) + x ^ 2) /
          (1 - (1 / 2 : ℝ) * x * (Real.sqrt 5 + 1) + x ^ 2) ∧
      4 + x * (Real.sqrt 5 - 1) ≠ 0 ∧
      4 - x * (Real.sqrt 5 + 1) ≠ 0 ∧
      chapter8Entry14A 5 x =
        (1 / 20 : ℝ) * Real.log ((1 + x) ^ 5 / (1 + x ^ 5)) +
          1 / (4 * Real.sqrt 5) *
            Real.log
              ((1 + (1 / 2 : ℝ) * x * (Real.sqrt 5 - 1) + x ^ 2) /
                (1 - (1 / 2 : ℝ) * x * (Real.sqrt 5 + 1) + x ^ 2)) +
          (1 / 10 : ℝ) * Real.sqrt (10 + 2 * Real.sqrt 5) *
            Real.arctan
              (x * Real.sqrt (10 + 2 * Real.sqrt 5) /
                (4 + x * (Real.sqrt 5 - 1))) +
          (1 / 10 : ℝ) * Real.sqrt (10 - 2 * Real.sqrt 5) *
            Real.arctan
              (x * Real.sqrt (10 - 2 * Real.sqrt 5) /
                (4 - x * (Real.sqrt 5 + 1))) := by
  -- Basic facts about √5.
  have hs_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_nonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt_one : (1 : ℝ) < Real.sqrt 5 := by nlinarith [hs_sq, hs_nonneg]
  have hs_lt_three : Real.sqrt 5 < (3 : ℝ) := by nlinarith [hs_sq, hs_nonneg]
  have h4 : (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) = 4 := by
    linear_combination hs_sq
  -- Reformulated upper bound: x < √5 - 1.
  have hx4 : x * (Real.sqrt 5 + 1) < 4 := by
    have h := hxUpper
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < Real.sqrt 5 + 1)] at h
    linarith [h]
  have hxUpper' : x < Real.sqrt 5 - 1 := by
    have h2 : x * (Real.sqrt 5 + 1) < (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) := by
      rw [h4]; exact hx4
    exact lt_of_mul_lt_mul_right h2 (by linarith)
  -- The two quadratics are always positive (complete the square).
  have hQ1 : ∀ u : ℝ, (0 : ℝ) < 1 + (1 / 2 : ℝ) * u * (Real.sqrt 5 - 1) + u ^ 2 := by
    intro u
    have hsq : (1 : ℝ) + (1 / 2 : ℝ) * u * (Real.sqrt 5 - 1) + u ^ 2
        = (u + (Real.sqrt 5 - 1) / 4) ^ 2 + (5 + Real.sqrt 5) / 8 := by
      linear_combination (-1 / 16) * hs_sq
    rw [hsq]
    have hnn := sq_nonneg (u + (Real.sqrt 5 - 1) / 4)
    linarith [hs_pos]
  have hQ2 : ∀ u : ℝ, (0 : ℝ) < 1 - (1 / 2 : ℝ) * u * (Real.sqrt 5 + 1) + u ^ 2 := by
    intro u
    have hsq : (1 : ℝ) - (1 / 2 : ℝ) * u * (Real.sqrt 5 + 1) + u ^ 2
        = (u - (Real.sqrt 5 + 1) / 4) ^ 2 + (5 - Real.sqrt 5) / 8 := by
      linear_combination (-1 / 16) * hs_sq
    rw [hsq]
    have hnn := sq_nonneg (u - (Real.sqrt 5 + 1) / 4)
    linarith [hs_lt_three]
  -- Factorization of 1 + u^5.
  have hfact : ∀ u : ℝ, (1 : ℝ) + u ^ 5 = (1 + u) *
      (1 + (1 / 2 : ℝ) * u * (Real.sqrt 5 - 1) + u ^ 2) *
      (1 - (1 / 2 : ℝ) * u * (Real.sqrt 5 + 1) + u ^ 2) := by
    intro u
    linear_combination ((1 + u) * u ^ 2 / 4) * hs_sq
  -- Every point of the integration interval lies in (-1, √5 - 1).
  have hmem : ∀ u : ℝ, u ∈ Set.uIcc 0 x → (-1 < u ∧ u < Real.sqrt 5 - 1) := by
    intro u hu
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h0, hx⟩ | ⟨hx, h0⟩
    · exact ⟨by linarith, by linarith [hxUpper']⟩
    · exact ⟨by linarith [hxLower], by linarith [hs_gt_one]⟩
  have h1u : ∀ u ∈ Set.uIcc 0 x, (0 : ℝ) < 1 + u := by
    intro u hu
    linarith [(hmem u hu).1]
  have hDu : ∀ u ∈ Set.uIcc 0 x, (0 : ℝ) < 1 + u ^ 5 := by
    intro u hu
    rw [hfact u]
    exact mul_pos (mul_pos (h1u u hu) (hQ1 u)) (hQ2 u)
  -- The arctan denominators do not vanish on the interval.
  have hneu : ∀ u ∈ Set.uIcc 0 x,
      4 + u * (Real.sqrt 5 - 1) ≠ 0 ∧ 4 - u * (Real.sqrt 5 + 1) ≠ 0 := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hmem u hu
    constructor
    · apply ne_of_gt
      have hpos : (0 : ℝ) < Real.sqrt 5 - 1 := by linarith
      have hmul := mul_lt_mul_of_pos_right hu1 hpos
      simp only [neg_mul, one_mul] at hmul
      linarith [hs_lt_three]
    · apply ne_of_gt
      have hmul := mul_lt_mul_of_pos_right hu2 (by linarith : (0 : ℝ) < Real.sqrt 5 + 1)
      rw [h4] at hmul
      linarith
  have hInt : IntervalIntegrable (fun u : ℝ => 1 / (1 + u ^ (5 : ℕ))) volume 0 x := by
    have hg : Continuous (fun u : ℝ => (1 : ℝ) + u ^ 5) := by continuity
    exact ContinuousOn.intervalIntegrable
      (ContinuousOn.div (f := fun _ : ℝ => (1 : ℝ))
        (g := fun u : ℝ => (1 : ℝ) + u ^ 5)
        continuousOn_const hg.continuousOn (fun u hu => (hDu u hu).ne'))
  -- Side conditions at x.
  have hx : x ∈ Set.uIcc 0 x := Set.right_mem_uIcc
  have hL1 : (0 : ℝ) < (1 + x) ^ 5 / (1 + x ^ 5) :=
    div_pos (pow_pos (h1u x hx) 5) (hDu x hx)
  have hL2 : (0 : ℝ) < (1 + (1 / 2 : ℝ) * x * (Real.sqrt 5 - 1) + x ^ 2) /
      (1 - (1 / 2 : ℝ) * x * (Real.sqrt 5 + 1) + x ^ 2) :=
    div_pos (hQ1 x) (hQ2 x)
  obtain ⟨hne1, hne2⟩ := hneu x hx
  -- Derivative of the closed form at each point of the interval.
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt
      (fun t => (1 / 20 : ℝ) * Real.log ((1 + t) ^ 5 / (1 + t ^ 5)) +
        1 / (4 * Real.sqrt 5) *
          Real.log ((1 + (1 / 2 : ℝ) * t * (Real.sqrt 5 - 1) + t ^ 2) /
            (1 - (1 / 2 : ℝ) * t * (Real.sqrt 5 + 1) + t ^ 2)) +
        (1 / 10 : ℝ) * Real.sqrt (10 + 2 * Real.sqrt 5) *
          Real.arctan (t * Real.sqrt (10 + 2 * Real.sqrt 5) /
            (4 + t * (Real.sqrt 5 - 1))) +
        (1 / 10 : ℝ) * Real.sqrt (10 - 2 * Real.sqrt 5) *
          Real.arctan (t * Real.sqrt (10 - 2 * Real.sqrt 5) /
            (4 - t * (Real.sqrt 5 + 1))))
      ((fun u : ℝ => 1 / (1 + u ^ 5)) t) t := by
    intro t ht
    have h1tne : (1 : ℝ) + t ≠ 0 := (h1u t ht).ne'
    have hD0ne : (1 : ℝ) + t ^ 5 ≠ 0 := (hDu t ht).ne'
    have hQ1ne := (hQ1 t).ne'
    have hQ2ne := (hQ2 t).ne'
    obtain ⟨hd1, hd2⟩ := hneu t ht
    -- Differentiate the two logarithmic ratios before inserting the factorization.
    have hnum : HasDerivAt ((fun u : ℝ => 1 + u) ^ 5) (5 * (1 + t) ^ 4) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).pow 5
    have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 5) (5 * t ^ 4) t := by
      simpa using ((hasDerivAt_id' t).pow 5).const_add 1
    have hA := (hasDerivAt_log_ratio hnum hden (pow_ne_zero 5 h1tne) hD0ne).const_mul
      (1 / 20 : ℝ)
    have hlin := (hasDerivAt_id' t).const_mul (1 / 2 : ℝ)
    have hsq : HasDerivAt ((fun u : ℝ => u) ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).pow 2
    have hQ1d := ((hlin.mul_const (Real.sqrt 5 - 1)).const_add 1).add hsq
    have hQ2d := ((hlin.mul_const (Real.sqrt 5 + 1)).const_sub 1).add hsq
    have hB := (hasDerivAt_log_ratio hQ1d hQ2d hQ1ne hQ2ne).const_mul
      (1 / (4 * Real.sqrt 5))
    -- Square facts for the arctan coefficients.
    have hk1sq : (Real.sqrt (10 + 2 * Real.sqrt 5)) ^ 2 = 10 + 2 * Real.sqrt 5 :=
      Real.sq_sqrt (by linarith [hs_pos])
    have hk2sq : (Real.sqrt (10 - 2 * Real.sqrt 5)) ^ 2 = 10 - 2 * Real.sqrt 5 :=
      Real.sq_sqrt (by linarith [hs_lt_three])
    -- Derivatives of the two arctan terms.
    have hC := hasDerivAt_arctan_piece (Real.sqrt (10 + 2 * Real.sqrt 5)) (Real.sqrt 5 - 1) t _
      hd1 hQ1ne (by linear_combination t ^ 2 * hk1sq + t ^ 2 * hs_sq)
    have hD := hasDerivAt_arctan_piece (Real.sqrt (10 - 2 * Real.sqrt 5)) (-(Real.sqrt 5 + 1)) t _
      (by rwa [mul_neg, ← sub_eq_add_neg]) hQ2ne
      (by linear_combination t ^ 2 * hk2sq + t ^ 2 * hs_sq)
    simp only [mul_neg, ← sub_eq_add_neg] at hD
    -- Combine over the common denominator, reducing powers of √5.
    convert ((hA.add hB).add hC).add hD using 1
    simp only [Pi.add_apply, Pi.pow_apply, hfact t, mul_one, hk1sq, hk2sq]
    generalize h₁ : 1 + 1 / 2 * t * (Real.sqrt 5 - 1) + t ^ 2 = Q₁ at hQ1ne ⊢
    generalize h₂ : 1 - 1 / 2 * t * (Real.sqrt 5 + 1) + t ^ 2 = Q₂ at hQ2ne ⊢
    field_simp
    subst Q₁ Q₂
    linear_combination (Real.sqrt 5 * (320 * t + 720 * t ^ 2)) * hs_sq
  refine ⟨hInt, hL1, hL2, hne1, hne2, ?_⟩
  change (∫ u in (0 : ℝ)..x, 1 / (1 + u ^ (5 : ℕ))) = _
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt

end

end Entry14VIntegral5

end MathlibExt.Analysis.Ramanujan.Part1Ch8
