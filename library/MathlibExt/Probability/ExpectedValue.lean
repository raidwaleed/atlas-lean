/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.SignedMonotoneConvergence

/-!
# Expected value of a real random variable

The expected value of a real random variable `X` on a probability space is a number in `[-∞, ∞]`,
the difference of the integrals of the positive and negative parts of `X`, and it exists unless both
integrals are infinite. This file defines it as a relation, `HasExpectedValue X m P`, so that no
value is given to a random variable that has no expected value.

The two theorems compare it with Mathlib's integrals: `∫⁻` for nonnegative random variables, and `∫`
for finite expected values. Mathlib's `∫ ω, X ω ∂P` is `0` when `X` is not integrable, even if its
expected value is infinite or does not exist.

## Main definitions

* `HasExpectedValue X m P`: the expected value of `X` under `P` exists and equals `m`.

## Main results

* `hasExpectedValue_iff_of_nonneg`: the expected value of a nonnegative random variable.
* `hasExpectedValue_coe_iff`: the random variables with a finite expected value.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Section 1.6
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Expected value of a random variable.** Let $X$ be a real random variable, that is, a
measurable function, on a probability space $(\Omega, \mathcal F, P)$. If $X \ge 0$, its *expected
value* is $EX = \int_\Omega X \, dP$, which always exists in $[0, \infty]$
(`hasExpectedValue_iff_of_nonneg`). In general, with $X^+ = \max(X, 0)$ and $X^- = \max(-X, 0)$, the
expected value of $X$ exists and equals $EX = EX^+ - EX^-$ whenever $EX^+ < \infty$ or
$EX^- < \infty$. In particular $EX$ exists and is finite when $E|X| < \infty$, that is, when $X$ is
integrable (`hasExpectedValue_coe_iff`). $EX$ is also called the mean of $X$.

`HasExpectedValue X m P` says that this expected value exists and equals $m \in [-\infty, \infty]$:
$P$ is a probability measure, $X$ is measurable, $EX^+ < \infty$ or $EX^- < \infty$, and
$m = EX^+ - EX^-$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., Section 1.6, definition of the
expected value. -/
def HasExpectedValue (X : Ω → ℝ) (m : EReal) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ HasExtendedLebesgueIntegral (fun ω ↦ (X ω : EReal)) m P

variable {X : Ω → ℝ} {m : EReal} {P : Measure Ω} [IsProbabilityMeasure P]

-- The definition in terms of the integrals of the positive and negative parts of `X`.
private lemma hasExpectedValue_iff : HasExpectedValue X m P ↔ Measurable X ∧
    (∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≠ ∞ ∨ ∫⁻ ω, ENNReal.ofReal (-X ω) ∂P ≠ ∞) ∧
    m = (∫⁻ ω, ENNReal.ofReal (X ω) ∂P : ℝ≥0∞) -
      (∫⁻ ω, ENNReal.ofReal (-X ω) ∂P : ℝ≥0∞).toEReal :=
  (and_iff_right ‹_›).trans
    (and_congr EReal.measurableEmbedding_coe.measurable_comp_iff Iff.rfl)

/-- **Expected value of a nonnegative random variable.** Let $P$ be a probability measure on
$\Omega$, let $X : \Omega \to \mathbb R$ be nonnegative $P$-almost everywhere, and let
$m \in [-\infty, \infty]$. Then the expected value of $X$ exists and equals $m$ if and only if $X$
is measurable and $m = \int_\Omega X \, dP$, the lower Lebesgue integral, in $[0, \infty]$. -/
theorem hasExpectedValue_iff_of_nonneg (h : 0 ≤ᵐ[P] X) :
    HasExpectedValue X m P ↔ Measurable X ∧ m = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
  have hneg : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂P = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (h.mono fun ω hω ↦ by simpa using hω)
  simp [hasExpectedValue_iff, hneg]

/-- **Finite expected values are integrals.** Let $P$ be a probability measure on $\Omega$, let
$X : \Omega \to \mathbb R$ and let $r$ be a real number. Then the expected value of $X$ exists and
equals $r$ if and only if $X$ is measurable and integrable and $\int_\Omega X \, dP = r$. -/
theorem hasExpectedValue_coe_iff {r : ℝ} :
    HasExpectedValue X r P ↔ Measurable X ∧ Integrable X P ∧ ∫ ω, X ω ∂P = r := by
  constructor
  · intro h
    obtain ⟨hX, -, hr⟩ := hasExpectedValue_iff.1 h
    have hneg : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂P ≠ ∞ := fun hn ↦ by simp [hn] at hr
    have hpos : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≠ ∞ := fun hp ↦ by
      rw [hp, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hneg)] at hr
      exact EReal.coe_ne_top r hr
    have hi : Integrable X P := by
      refine ⟨hX.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
        ((lintegral_add_left hX.ennreal_ofReal _).trans_lt
          (ENNReal.add_lt_top.2 ⟨hpos.lt_top, hneg.lt_top⟩))⟩
      rw [Real.eNorm_eq_ofReal_abs, abs_eq_max_neg, ENNReal.ofReal_max]
      exact max_le_add_of_nonneg zero_le zero_le
    exact ⟨hX, hi, EReal.coe_injective
      ((hasExtendedLebesgueIntegral_of_integrable hX hi).unique h.2)⟩
  · rintro ⟨hX, hi, rfl⟩
    exact ⟨‹_›, hasExtendedLebesgueIntegral_of_integrable hX hi⟩

end ProbabilityTheory
