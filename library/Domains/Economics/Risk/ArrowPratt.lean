/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

/-!
# Arrow–Pratt risk aversion of CARA and CRRA utility

The Arrow–Pratt coefficient of absolute risk aversion of a Bernoulli utility `u` is
`A(x) = -u''(x) / u'(x)` and the coefficient of relative risk aversion is `R(x) = x A(x)`
(computed with `deriv`). Exponential (CARA) utility `-exp(-a x)` has constant absolute risk
aversion `a` at every wealth level for `a > 0` (the increasing, strictly concave case), and
isoelastic (CRRA) utility `x^(1-γ) / (1-γ)` (`log x` when `γ = 1`) has constant relative risk
aversion `γ` at every positive wealth level.

A concave utility `u` on an interval is risk averse in the sense of Jensen's inequality:
for an integrable lottery `X` taking values in the interval with `u(X)` integrable, expected
utility is at most the utility of the mean. For strictly concave utility, equality holds only
for an almost surely constant lottery.

## Main results

* `absoluteRiskAversion_caraUtility`: CARA utility with `a > 0` has absolute risk aversion `a`.
* `relativeRiskAversion_crraUtility`: CRRA utility has relative risk aversion `γ` on `x > 0`.
* `integral_mem_and_integral_comp_le`: Jensen's inequality for a concave utility on an interval.
* `integral_mem_and_integral_comp_le_and_eq_iff`: the strict form for a strictly concave utility.

## References

* J. W. Pratt, "Risk aversion in the small and in the large", Econometrica 32 (1964), 122--136.
* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford University
  Press (1995), Section 6.C (Arrow–Pratt coefficients).
* J. R. Norris, *Probability and Measure*, University of Cambridge lecture notes, §4.3,
  Lemma 4.3.1 and Theorem 4.3.2 (a supporting line at an interior point, and Jensen's inequality
  for convex functions on an interval, applied here to `-u`).
* M. Schweizer and B. Kotlov, *Mathematical Finance: Exercise Sheet 8*, ETH Zürich, Fall 2023,
  Solution 8.1(a) (the strict inequality for a lottery that is not almost surely constant).
-/

namespace MathlibExt.Economics.Risk

open Real

/-- Arrow–Pratt coefficient of absolute risk aversion `A(x) = -u''(x) / u'(x)`. A derivative that
does not exist is taken to be `0`, and the quotient is `0` when `u'(x) = 0`. -/
noncomputable def absoluteRiskAversion (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x / deriv u x

/-- Arrow–Pratt coefficient of relative risk aversion `R(x) = -x u''(x) / u'(x) = x A(x)`. It uses
the conventions of `absoluteRiskAversion`: a missing derivative is `0`, and the quotient is `0` when
`u'(x) = 0`. -/
noncomputable def relativeRiskAversion (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * absoluteRiskAversion u x

/-- Constant absolute risk aversion (CARA, exponential) utility `u(x) = -exp(-a x)`. -/
noncomputable def caraUtility (a : ℝ) (x : ℝ) : ℝ :=
  -exp (-(a * x))

/-- Constant relative risk aversion (CRRA, isoelastic) utility of wealth `x`:
`u(x) = x^(1-γ) / (1-γ)` for `γ ≠ 1` and `u(x) = log x` for `γ = 1`. It is defined for every real
`x`: at `x = 0` the conventions `log 0 = 0` and `0^y = 0` for `y ≠ 0` make it `0`, and for `x < 0`
it uses `log x = log |x|` and `x^y = |x|^y cos(π y)`; the intended domain is `x > 0`. -/
noncomputable def crraUtility (γ : ℝ) (x : ℝ) : ℝ :=
  if γ = 1 then log x else x ^ (1 - γ) / (1 - γ)

/-- CARA utility with `a > 0` (increasing and strictly concave) has constant absolute risk
aversion `a` at every wealth level. -/
theorem absoluteRiskAversion_caraUtility {a : ℝ} (ha : 0 < a) (x : ℝ) :
    absoluteRiskAversion (caraUtility a) x = a := by
  have h1 (y : ℝ) : HasDerivAt (caraUtility a) (a * exp (-(a * y))) y :=
    ((hasDerivAt_const_mul a).fun_neg.exp.fun_neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => a * exp (-(a * y))) (-(a ^ 2) * exp (-(a * x))) x :=
    ((hasDerivAt_const_mul a).fun_neg.exp.const_mul a).congr_deriv (by ring)
  rw [absoluteRiskAversion, deriv_eq h1, h2.deriv]
  field_simp

/-- CRRA utility has constant relative risk aversion `γ` at every positive wealth level. -/
theorem relativeRiskAversion_crraUtility (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    relativeRiskAversion (crraUtility γ) x = γ := by
  have hderiv : deriv (crraUtility γ) = fun y => y ^ (-γ) := by
    funext y
    unfold crraUtility
    by_cases hγ : γ = 1
    · simp only [hγ, ↓reduceIte, Real.deriv_log, Real.rpow_neg_one]
    · simp only [ite_eq_right hγ]
      rw [deriv_div_const, Real.deriv_rpow_const, sub_right_comm, sub_self, zero_sub]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hγ))
  have hpow : x ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [relativeRiskAversion, absoluteRiskAversion, hderiv, Real.deriv_rpow_const,
    Real.rpow_sub_one hx.ne']
  field_simp

section IntervalJensen

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

-- An integrable random variable bounded below by its mean is almost surely equal to it.
private theorem ae_eq_integral_of_integral_le {X : Ω → ℝ} (hX : Integrable X P)
    (h : ∀ ω, (∫ ω, X ω ∂P) ≤ X ω) : X =ᵐ[P] fun _ => ∫ ω, X ω ∂P := by
  set m := ∫ ω, X ω ∂P with hm
  have hint : Integrable (fun ω => X ω - m) P := hX.sub (integrable_const m)
  have h0 : ∫ ω, (X ω - m) ∂P = 0 := by
    rw [integral_sub hX (integrable_const m)]
    simp [← hm]
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (h ω)) hint).1 h0
  filter_upwards [this] with ω hω
  simpa [sub_eq_zero] using hω

-- For an integrable random variable valued in the interval `I`, either it is almost surely constant
-- or its mean is an interior point of `I`.
private theorem ae_eq_integral_or_integral_mem_interior {I : Set ℝ} (hI : I.OrdConnected)
    {X : Ω → ℝ} (hX : Integrable X P) (hXI : ∀ ω, X ω ∈ I) :
    (X =ᵐ[P] fun _ => ∫ ω, X ω ∂P) ∨ (∫ ω, X ω ∂P) ∈ interior I := by
  set m := ∫ ω, X ω ∂P with hm
  by_cases h : (∃ ω, X ω < m) ∧ ∃ ω, m < X ω
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    right
    refine mem_interior.2 ⟨Ioo (X a) (X b), ?_, isOpen_Ioo, ⟨ha, hb⟩⟩
    exact Ioo_subset_Icc_self.trans (hI.out (hXI a) (hXI b))
  · left
    rcases not_and_or.1 h with h | h
    · push Not at h
      exact ae_eq_integral_of_integral_le P hX h
    · push Not at h
      have hneg : Integrable (fun ω => -X ω) P := hX.neg
      have := ae_eq_integral_of_integral_le P hneg (fun ω => by
        rw [integral_neg]
        exact neg_le_neg (h ω))
      filter_upwards [this] with ω hω
      have h2 : -X ω = -m := by rw [hω, integral_neg]
      simpa using h2

-- A concave function on a set has a supporting line at each interior point.
private theorem exists_supporting_line {I : Set ℝ} {u : ℝ → ℝ} (hu : ConcaveOn ℝ I u) {m : ℝ}
    (hm : m ∈ interior I) : ∃ d : ℝ, ∀ x ∈ I, u x ≤ u m + d * (x - m) := by
  have hf : ConvexOn ℝ I (-u) := hu.neg
  set d' := derivWithin (-u) (Ioi m) m
  refine ⟨-d', fun x hx => ?_⟩
  rcases lt_trichotomy x m with hxm | rfl | hxm
  · have h1 := hf.slope_le_leftDeriv_of_mem_interior hx hm hxm
    have h2 := hf.leftDeriv_le_rightDeriv_of_mem_interior hm
    have h3 : slope (-u) x m ≤ d' := h1.trans h2
    rw [slope_def_field] at h3
    have hpos : 0 < m - x := sub_pos.2 hxm
    rw [div_le_iff₀ hpos] at h3
    simp only [Pi.neg_apply] at h3
    nlinarith
  · simp
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hm hx hxm
    rw [slope_def_field] at h1
    have hpos : 0 < x - m := sub_pos.2 hxm
    rw [le_div_iff₀ hpos] at h1
    simp only [Pi.neg_apply] at h1
    nlinarith

-- The expectation of a line through `(m, u m)` at the mean `m` is `u m`.
private theorem integral_line_eq {X : Ω → ℝ} (hX : Integrable X P) (a d : ℝ) :
    ∫ ω, (a + d * (X ω - ∫ ω, X ω ∂P)) ∂P = a := by
  set m := ∫ ω, X ω ∂P with hm
  have hsub : Integrable (fun ω => d * (X ω - m)) P := (hX.sub (integrable_const m)).const_mul d
  rw [integral_add (integrable_const _) hsub, integral_const_mul]
  rw [integral_sub hX (integrable_const m)]
  simp [← hm]

-- An almost surely constant random variable has `E[u(X)] = u(c)`.
private theorem integral_comp_of_ae_eq_const {u : ℝ → ℝ} {X : Ω → ℝ} {c : ℝ}
    (h : X =ᵐ[P] fun _ => c) : ∫ ω, u (X ω) ∂P = u c := by
  have : (fun ω => u (X ω)) =ᵐ[P] fun _ => u c := h.fun_comp u
  rw [integral_congr_ae this]
  simp

/-- **Jensen's inequality for a concave utility on an interval.** Let `P` be a probability
measure, `I ⊆ ℝ` an interval (an order-connected set), `u` concave on `I`, and `X` an integrable
random variable with values in `I` such that `u ∘ X` is integrable. Then the mean `m = E[X]` lies
in `I` and `E[u(X)] ≤ u(m)`. The utility is a function on `ℝ`; only its values on `I` matter. -/
theorem integral_mem_and_integral_comp_le {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ I u) {X : Ω → ℝ} (hX : Integrable X P) (hXI : ∀ ω, X ω ∈ I)
    (huX : Integrable (fun ω => u (X ω)) P) :
    (∫ ω, X ω ∂P) ∈ I ∧ ∫ ω, u (X ω) ∂P ≤ u (∫ ω, X ω ∂P) := by
  rcases ae_eq_integral_or_integral_mem_interior P hI hX hXI with h | h
  · obtain ⟨ω, hω⟩ := h.exists
    exact ⟨Set.mem_of_eq_of_mem hω.symm (hXI ω), (integral_comp_of_ae_eq_const P h).le⟩
  · refine ⟨interior_subset h, ?_⟩
    obtain ⟨d, hd⟩ := exists_supporting_line hu h
    have hline : Integrable (fun ω => u (∫ ω, X ω ∂P) + d * (X ω - ∫ ω, X ω ∂P)) P :=
      (integrable_const _).add ((hX.sub (integrable_const _)).const_mul d)
    calc ∫ ω, u (X ω) ∂P
        ≤ ∫ ω, (u (∫ ω, X ω ∂P) + d * (X ω - ∫ ω, X ω ∂P)) ∂P :=
          integral_mono huX hline fun ω => hd (X ω) (hXI ω)
      _ = u (∫ ω, X ω ∂P) := integral_line_eq P hX _ d

/-- **Strict Jensen inequality for a nonconstant lottery.** Let `P` be a probability measure,
`I ⊆ ℝ` an interval (an order-connected set), `u` strictly concave on `I`, and `X` an integrable
random variable with values in `I` such that `u ∘ X` is integrable. Then the mean `m = E[X]` lies
in `I`, `E[u(X)] ≤ u(m)`, and `E[u(X)] = u(m)` if and only if `X = m` almost surely. In
particular the inequality is strict if `X` is not almost surely constant. The utility is a
function on `ℝ`; only its values on `I` matter. -/
theorem integral_mem_and_integral_comp_le_and_eq_iff {I : Set ℝ} (hI : I.OrdConnected)
    {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ I u) {X : Ω → ℝ} (hX : Integrable X P)
    (hXI : ∀ ω, X ω ∈ I) (huX : Integrable (fun ω => u (X ω)) P) :
    (∫ ω, X ω ∂P) ∈ I ∧ ∫ ω, u (X ω) ∂P ≤ u (∫ ω, X ω ∂P) ∧
      (∫ ω, u (X ω) ∂P = u (∫ ω, X ω ∂P) ↔ X =ᵐ[P] fun _ => ∫ ω, X ω ∂P) ∧
      ((¬ ∃ c : ℝ, X =ᵐ[P] fun _ => c) → ∫ ω, u (X ω) ∂P < u (∫ ω, X ω ∂P)) := by
  obtain ⟨hmem, hle⟩ := integral_mem_and_integral_comp_le P hI hu.concaveOn hX hXI huX
  set m := ∫ ω, X ω ∂P with hm
  have hiff : ∫ ω, u (X ω) ∂P = u m ↔ X =ᵐ[P] fun _ => m := by
    refine ⟨fun heq => ?_, fun h => integral_comp_of_ae_eq_const P h⟩
    rcases ae_eq_integral_or_integral_mem_interior P hI hX hXI with h | hint
    · exact h
    · obtain ⟨d, hd⟩ := exists_supporting_line hu.concaveOn hint
      have hline : Integrable (fun ω => u m + d * (X ω - m)) P :=
        (integrable_const _).add ((hX.sub (integrable_const m)).const_mul d)
      have hg : Integrable (fun ω => u m + d * (X ω - m) - u (X ω)) P := hline.sub huX
      have hg0 : ∫ ω, (u m + d * (X ω - m) - u (X ω)) ∂P = 0 := by
        rw [integral_sub hline huX, integral_line_eq P hX, heq]
        ring
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun ω => sub_nonneg.2 (hd (X ω) (hXI ω))) hg).1 hg0
      filter_upwards [hae] with ω hω
      have hω' : u (X ω) = u m + d * (X ω - m) := by
        have := hω
        simp only [Pi.zero_apply] at this
        linarith
      by_contra hne
      have hx := hXI ω
      have hlt := hu.2 hx hmem hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hyI : (1 / 2 : ℝ) • X ω + (1 / 2 : ℝ) • m ∈ I :=
        hu.1 hx hmem (by norm_num) (by norm_num) (by norm_num)
      have hy := hd _ hyI
      simp only [smul_eq_mul] at hlt hy
      nlinarith
  exact ⟨hmem, hle, hiff, fun hnc => lt_of_le_of_ne hle fun heq => hnc ⟨m, hiff.1 heq⟩⟩

end IntervalJensen

end MathlibExt.Economics.Risk
