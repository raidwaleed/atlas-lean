/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Conditional.ProportionalFibers
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

open Set MeasureTheory ProbabilityTheory MathlibExt

/-- Equal weights of two normalize to halves. The joint formula still applies at the missing
value `true` of the constant mixing variable, with no hypothesis about conditioning on it. -/
example :
    let μ := uniformOn (univ : Set Bool)
    let Y : Bool → Bool := fun _ ↦ false
    μ.real {x | x = true} = 1 / 2 ∧
      ∀ i, μ.real {x | x = i ∧ Y x = true} = 1 / 2 * μ.real {x | Y x = true} := by
  intro μ Y
  have h := conditional_finite_factorization μ id Y univ (fun _ ↦ 2)
    (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) .univ (fun _ ↦ by norm_num)
    (by norm_num [Fintype.sum_bool]) (by
      rintro (_ | _) hj
      · refine ⟨1 / 4, by norm_num, fun i ↦ ?_⟩
        rw [show {x | Y x = false} = univ by ext; simp [Y], inter_univ, inter_univ,
          probReal_univ, div_one]
        change μ.real {i} = _
        rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
        norm_num [ENNReal.toReal_div]
      · simp [Y] at hj)
  simpa only [inter_univ, probReal_univ, div_one, id_eq, Fintype.sum_bool,
    show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num] using
      And.intro (h.2.2.1 true) (fun i ↦ h.2.1 i true)

/-- Conditioning can change a marginal even when all conditional rectangles factor. -/
example : ∃ (μ : Measure (Fin 3)) (X : Fin 3 → Bool) (Y : Fin 3 → Fin 3) (H : Set (Fin 3)),
    let p := fun A ↦ μ.real (A ∩ H) / μ.real H
    0 < μ.real H ∧ p {x | Y x = 0} ≠ μ.real {x | Y x = 0} ∧
      ∀ A B, p (X ⁻¹' A ∩ Y ⁻¹' B) = p (X ⁻¹' A) * p (Y ⁻¹' B) := by
  obtain ⟨μ, X, Y, H, w, hμ, hw, hW, hprop, hpos, hne⟩ :=
    exists_proportional_fibers_changed_marginal
  have h := conditional_finite_factorization μ X Y H w (fun _ ↦ .of_discrete)
    (fun _ ↦ .of_discrete) .of_discrete hw hW hprop
  exact ⟨μ, X, Y, H, hpos, hne, h.2.2.2⟩
