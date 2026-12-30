/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdFeedbackAttraction
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdPeakReduction
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdExponentialDecay
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdInputInvariance
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdRelativeDegreeTwo
public import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdCompartmentLimits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Vaccination and the infected outputs of the age-structured SIRD system

The open-loop targets concern nonnegative, locally integrable vaccination rates. In contrast,
the quotient feedback is defined for control purposes only until an infectious contact pressure
or a susceptible count vanishes. We ask for local existence there, and a decay estimate uniform
in both the initial state and the length of the regular interval. The estimate uses the initial
slope as well as the initial count, including for a class with no initial infections.
No global continuation of the singular law is presumed.

Relative degree refers to the `2n` interacting variables, not the cumulative recoveries and
deaths. Contacts may vanish. For saturation the roadmap does not specify an interpolation.
We use a family of Lipschitz tapers with a clipping bound that goes to zero at either cutoff
or at zero infection pressure.

The death-only observer result has its own roadmap entry,
*High-gain observer from death counts for the age-structured SIRD model*, and is not stated here.

The attributions and section numbers below come from the ATLAS roadmap, not from an
independent reading of the paper (not read; unverified).
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-- Sonveaux, Prieur, Besançon and Winkin state that nonnegative vaccination allows forward
evolution in the population box. The existence target asks for a solution on the whole half-line
from each state in the box for nonnegative rates integrable on every finite initial interval.
The rates need not be continuous.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_input_exists (u : ℝ → Fin n → ℝ) (hu : ∀ t ≥ 0, ∀ k, 0 ≤ u t k)
    (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn u x (Ici 0)

variable (a : Gains n)

/-- Sonveaux, Prieur, Besançon and Winkin state that the quotient feedback linearizes the
infected dynamics on `𝒟`. The local existence target for this law with positive gains asks for
a solution from every regular admissible state that stays in `𝒟` for some positive time.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_linearizing_local_solution (x₀ : State n) (h₀ : x₀ ∈ m.box ∩ m.domain) :
    ∃ T > 0, ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t ∈ m.domain

/-- Sonveaux, Prieur, Besançon and Winkin state that the following gains ensure nonnegative
vaccination at every regular state in the box. In each class put `b = maxⱼ γⱼ + ∑ⱼ Mₖⱼ`,
where `γ` is the total removal rate, and take `α₁ > γₖ b` and `α₂ = γₖ + b`. Each solution
under the quotient law from the box stays in the box for as long as it stays in `𝒟`.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates nonnegativity in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_gain_invariance (ha : m.GainCondition a) :
    (∀ y ∈ m.box ∩ m.domain, ∀ k, 0 ≤ m.law a y k) ∧
    ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      ∀ t ∈ Icc 0 T, x t ∈ m.box

/-- Sonveaux, Prieur, Besançon and Winkin state that a smaller box is forward invariant.
For positive thresholds satisfying `λ (∑ⱼ Mₖⱼ) sₖ ≤ γₖ iₖ` in each class, including zero
contact rows, the initial bounds `S ≤ s`, `I ≤ i` on an admissible state persist throughout
`[0,T]` for any `T ≥ 0` and any integrable nonnegative input on that interval.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates the invariance lemma in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_threshold_invariance (s i : Fin n → ℝ) (hs : ∀ k, 0 < s k)
    (hi : ∀ k, 0 < i k)
    (hb : ∀ k, m.transmission * (∑ j, m.contact k j) * s k ≤ m.removal k * i k)
    (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin n → ℝ) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (hint : IntervalIntegrable u volume 0 T) (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hsub : (x 0).1.1 ≤ s ∧ (x 0).1.2 ≤ i) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, (x t).1.1 ≤ s ∧ (x t).1.2 ≤ i

/-- Sonveaux, Prieur, Besançon and Winkin state that saturated feedback with the prescribed
gains keeps the disease-free set pointwise attractive. Here the feedback is Lipschitz, the
gains satisfy the nonnegativity prescription and each class has positive cutoffs whose sum
is below its size. On the box clip the raw law symmetrically at the minimum of a positive cap,
a positive multiple of the smaller cutoff excess (positive part), and a positive multiple of
infection pressure, with fixed multipliers per class. The rates are nonnegative on the box.
From each admissible initial state there is a global solution, and every such solution
converges in all four compartments to one disease-free equilibrium with no continuing
vaccination flow.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates saturated feedback in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_saturated_attraction (ha : m.GainCondition a) (s i : Fin n → ℝ)
    (cap : ℝ) (θ : State n → Fin n → ℝ) (hsat : m.IsSaturation a s i cap θ)
    (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    (∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) ∧
    (∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0)) ∧
    ∀ x : ℝ → State n, x 0 = x₀ → m.IsSolutionOn (θ ∘ x) x (Ici 0) → m.TendsToDiseaseFree θ x

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
