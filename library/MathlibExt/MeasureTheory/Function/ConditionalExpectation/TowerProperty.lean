/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Versions of a conditional expectation and the tower property

A conditional expectation `E(X | m)` is determined only up to a null set: any `m`-measurable
function with the same integrals as `X` over the sets of `m` is a *version* of it. Mathlib's
`P[X | m]` (`MeasureTheory.condExp`) is one chosen version. This file defines versions and proves
the tower property for all of them.

## Main definitions

* `MeasureTheory.IsCondExp`: `Y` is a version of `E(X | m)`.

## Main results

* `MeasureTheory.isCondExp_condExp`: Mathlib's `P[X | m]` is a version of `E(X | m)`.
* `MeasureTheory.IsCondExp.ae_eq_condExp`: every version equals Mathlib's `P[X | m]` almost
  everywhere.
* `MeasureTheory.IsCondExp.tower_property`: for `m₁ ≤ m₂`, almost surely
  `E(E(X | m₁) | m₂) = E(X | m₁)` and `E(E(X | m₂) | m₁) = E(X | m₁)`, for all versions.
-/

public section

namespace MeasureTheory

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {X Y : Ω → ℝ}

/-- **Conditional expectation given a σ-algebra.** Let `P` be a measure on a measurable space
`(Ω, m₀)`, let `m` be a σ-algebra on `Ω` and let `X : Ω → ℝ`. A function `Y : Ω → ℝ` is a
*version* of the conditional expectation `E(X | m)` when

1. `Y` is `m`-measurable, and
2. `∫_A X dP = ∫_A Y dP` for every `A` in `m`.

This is the usual definition when `P` is a probability measure, `m ≤ m₀` and `X` is integrable;
results assume this where they need it. In Lean, the integral over `A` of a function that is not
integrable on `A` is `0`. In the usual setting this adds no version, because every `Y` with the
two properties is integrable.

Source: [R. Durrett, *Probability: Theory and Examples* (Section 4.1, definition of conditional
expectation, pp. 205–206)][durrett2019probability]. -/
structure IsCondExp (m : MeasurableSpace Ω) (P : Measure[m₀] Ω) (X Y : Ω → ℝ) : Prop where
  measurable : Measurable[m] Y
  setIntegral_eq : ∀ A, MeasurableSet[m] A → ∫ ω in A, X ω ∂P = ∫ ω in A, Y ω ∂P

/-- **Mathlib's conditional expectation is a version.** Let $P$ be a measure on a measurable space
$(\Omega, \mathcal{F}_0)$ whose restriction to a σ-algebra $\mathcal{F} \subseteq \mathcal{F}_0$
is σ-finite, as it is when $P$ is finite, and let $X : \Omega \to \mathbb{R}$ be integrable. Then
the function $P[X \mid \mathcal{F}]$ that Mathlib chooses (`MeasureTheory.condExp`) is a version of
the conditional expectation $E(X \mid \mathcal{F})$: it is $\mathcal{F}$-measurable, and
$\int_A X \, dP = \int_A P[X \mid \mathcal{F}] \, dP$ for every $A \in \mathcal{F}$. In particular,
a version exists.

Source: [R. Durrett, *Probability: Theory and Examples* (Section 4.1, existence of conditional
expectation, pp. 206–207)][durrett2019probability], for the existence of a version when $P$ is a
probability measure. -/
theorem isCondExp_condExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] (hX : Integrable X P) :
    IsCondExp m P X (P[X | m]) :=
  ⟨stronglyMeasurable_condExp.measurable, fun _ hA => (setIntegral_condExp hm hX hA).symm⟩

namespace IsCondExp

/-- **Every version of a conditional expectation equals Mathlib's almost everywhere.** Let $P$ be
a finite measure on a measurable space $(\Omega, \mathcal{F}_0)$, let
$\mathcal{F} \subseteq \mathcal{F}_0$ be a σ-algebra and let $X : \Omega \to \mathbb{R}$ be
integrable. Let $Y : \Omega \to \mathbb{R}$ be a version of the conditional expectation
$E(X \mid \mathcal{F})$: it is $\mathcal{F}$-measurable, and $\int_A X \, dP = \int_A Y \, dP$ for
every $A \in \mathcal{F}$, where the integral over $A$ of a function that is not integrable on $A$
is $0$. Then $Y = P[X \mid \mathcal{F}]$ almost everywhere, where $P[X \mid \mathcal{F}]$ is the
version that Mathlib chooses (`MeasureTheory.condExp`).

This allows results about Mathlib's chosen version to be transferred to arbitrary versions
whenever the conclusion is invariant under almost-everywhere equality.

Source: [R. Durrett, *Probability: Theory and Examples* (Section 4.1, uniqueness of conditional
expectation, p. 206)][durrett2019probability], for a probability measure and any two versions. -/
theorem ae_eq_condExp [IsFiniteMeasure P] (hm : m ≤ m₀) (hX : Integrable X P)
    (hY : IsCondExp m P X Y) : Y =ᵐ[P] P[X | m] := by
  -- `Y` is not assumed to be integrable. On the sets `{|Y| ≤ n}` it is bounded, so the two
  -- functions agree almost everywhere there, and these sets cover the space.
  let S (n : ℕ) : Set Ω := Y ⁻¹' Set.Icc (-n) n
  have hS (n : ℕ) : MeasurableSet[m] (S n) := hY.measurable measurableSet_Icc
  have key (n : ℕ) : (S n).indicator Y =ᵐ[P] (S n).indicator (P[X | m]) := by
    have hYS : Measurable[m] ((S n).indicator Y) := hY.measurable.indicator (hS n)
    have hbound (ω : Ω) : ‖(S n).indicator Y ω‖ ≤ n := by
      by_cases h : ω ∈ S n
      · simpa [h] using abs_le.2 h
      · simp [h]
    refine .trans (ae_eq_condExp_of_forall_setIntegral_eq hm (hX.indicator (hm _ (hS n)))
      (fun _ _ _ => (Integrable.of_bound (hYS.mono hm le_rfl).aestronglyMeasurable n
        (.of_forall hbound)).integrableOn) (fun A hA _ => ?_) hYS.aestronglyMeasurable)
      (condExp_indicator hX (hS n))
    rw [setIntegral_indicator (hm _ (hS n)), setIntegral_indicator (hm _ (hS n)),
      hY.setIntegral_eq _ (hA.inter (hS n))]
  filter_upwards [ae_all_iff.2 key] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge |Y ω|
  have hωS : ω ∈ S n := abs_le.1 hn
  simpa only [Set.indicator_of_mem hωS] using hω n

/-- **Tower property of conditional expectation.** Let `P` be a probability measure on a
measurable space `(Ω, m₀)`, let `m₁ ≤ m₂ ≤ m₀` be σ-algebras and let `X : Ω → ℝ` be integrable.
Then, almost surely,

1. `E(E(X | m₁) | m₂) = E(X | m₁)`, and
2. `E(E(X | m₂) | m₁) = E(X | m₁)`,

whichever versions (`MeasureTheory.IsCondExp`) are taken. That is, let `Y` be a version of
`E(X | m₁)`. Then `Z = Y` almost surely in each of two cases: `Z` is a version of `E(Y₁ | m₂)` for
some version `Y₁` of `E(X | m₁)`, or `Z` is a version of `E(Y₂ | m₁)` for some version `Y₂` of
`E(X | m₂)`.

Source: [R. Durrett, *Probability: Theory and Examples* (Theorem 4.1.13,
p. 212)][durrett2019probability]. -/
theorem tower_property [IsProbabilityMeasure P] (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (hX : Integrable X P) (hY : IsCondExp m₁ P X Y) :
    (∀ Y₁ Z, IsCondExp m₁ P X Y₁ → IsCondExp m₂ P Y₁ Z → Z =ᵐ[P] Y) ∧
      ∀ Y₂ Z, IsCondExp m₂ P X Y₂ → IsCondExp m₁ P Y₂ Z → Z =ᵐ[P] Y := by
  have h₁ : m₁ ≤ m₀ := h₁₂.trans h₂
  refine ⟨fun Y₁ Z hY₁ hZ => ?_, fun Y₂ Z hY₂ hZ => ?_⟩
  · -- `Y₁` is `m₂`-measurable, so it is a version of its own conditional expectation given `m₂`.
    have hint : Integrable Y₁ P := integrable_condExp.congr (hY₁.ae_eq_condExp h₁ hX).symm
    have hself : IsCondExp m₂ P Y₁ Y₁ := ⟨hY₁.measurable.mono h₁₂ le_rfl, fun _ _ => rfl⟩
    exact ((hZ.ae_eq_condExp h₂ hint).trans (hself.ae_eq_condExp h₂ hint).symm).trans
      ((hY₁.ae_eq_condExp h₁ hX).trans (hY.ae_eq_condExp h₁ hX).symm)
  · -- Over a set of `m₁`, which is also in `m₂`, `X`, `Y₂` and `Z` have the same integral.
    have hver : IsCondExp m₁ P X Z := ⟨hZ.measurable, fun A hA =>
      (hY₂.setIntegral_eq A (h₁₂ A hA)).trans (hZ.setIntegral_eq A hA)⟩
    exact (hver.ae_eq_condExp h₁ hX).trans (hY.ae_eq_condExp h₁ hX).symm

end IsCondExp

end MeasureTheory
