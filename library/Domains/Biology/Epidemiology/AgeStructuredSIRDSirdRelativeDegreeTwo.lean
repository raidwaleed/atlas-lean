/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Relative degree two of the infected outputs of the age-structured SIRD system

Below, `Parameters` is `Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters`. This module
computes the directional derivatives of each infected count and of its slope `Parameters.slope`
along the controlled field `Parameters.field`, at an arbitrary state and for an arbitrary input.
The hazard `Parameters.force` is linear in the infected counts. On the line through a state in
the direction of the field, each infected count is therefore affine in the line parameter, and
its slope is a product of two affine functions less a multiple of a third. The product rule gives
`Parameters.drift` plus `Parameters.coefficient` times the vaccination rate of the same class. As
the efficacies are positive, the coefficients are all nonzero exactly on `Parameters.domain`,
where the definition of the slope can be solved for the susceptible count.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_relative_degree_two`: at every
  state and for every input, the directional derivative of each infected count is its
  `Parameters.slope`, and that of the slope is `Parameters.drift` plus `Parameters.coefficient`
  times the input of the same class. All coefficients are nonzero if and only if the state lies
  in `Parameters.domain`. There each susceptible count is the sum of the slope and the removal
  rate times the infected count, divided by the hazard.

## References

The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD

variable {n : ℕ} (m : Parameters n)

/-- The hazard is affine along a line of infected counts. -/
private theorem force_add_smul (i j : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    m.force (i + t • j) k = m.force i k + t * m.force j k := by
  simp only [Parameters.force, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_div,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- An affine function of the line parameter has its linear coefficient as derivative. -/
private theorem hasDerivAt_add_mul (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using HasDerivAt.const_add a (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) b)

/-- Sonveaux, Prieur, Besançon and Winkin state that each infected output has relative degree
two on `𝒟`. At every state its directional derivative along the controlled field is independent
of the input. The directional derivative of its slope is affine in the corresponding input
alone. All diagonal coefficients are nonzero precisely on `𝒟`, where the infected counts and
slopes recover the susceptible counts.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_relative_degree_two (x : State n) :
    (∀ (u : Fin n → ℝ) (k : Fin n),
      HasDerivAt (fun t : ℝ => (x + t • m.field x u).1.2 k) (m.slope x k) 0 ∧
      HasDerivAt (fun t : ℝ => m.slope (x + t • m.field x u) k)
        (m.drift x k + m.coefficient x k * u k) 0) ∧
    ((∀ k, m.coefficient x k ≠ 0) ↔ x ∈ m.domain) ∧
    (x ∈ m.domain → ∀ k, x.1.1 k = (m.slope x k + m.removal k * x.1.2 k) / m.force x.1.2 k) := by
  refine ⟨fun u k => ⟨hasDerivAt_add_mul _ _, ?_⟩, ?_, fun hx k => ?_⟩
  · have hS := hasDerivAt_add_mul (x.1.1 k) ((m.field x u).1.1 k)
    have hF := hasDerivAt_add_mul (m.force x.1.2 k) (m.force (m.slope x) k)
    have hI := hasDerivAt_add_mul (x.1.2 k) (m.slope x k)
    have hline : (fun t : ℝ => m.slope (x + t • m.field x u) k) = fun t : ℝ =>
        (x.1.1 k + t * (m.field x u).1.1 k) * (m.force x.1.2 k + t * m.force (m.slope x) k) -
          m.removal k * (x.1.2 k + t * m.slope x k) := by
      funext t
      rw [← force_add_smul]
      rfl
    rw [hline]
    refine (HasDerivAt.fun_sub (HasDerivAt.fun_mul hS hF)
      (HasDerivAt.const_mul (m.removal k) hI)).congr_deriv ?_
    simp only [Parameters.drift, Parameters.coefficient, Parameters.field]
    ring
  · simp only [Parameters.domain, Parameters.coefficient, Set.mem_ofPred_eq, neg_ne_zero,
      mul_ne_zero_iff, (m.efficacy_mem _).1.ne', ne_eq, not_false_eq_true, true_and]
  · rw [eq_div_iff (hx k).2]
    simp only [Parameters.slope]
    ring

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
