/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.SymmetricTwoStateDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for `WantedExt.Physics.symmetricTwoState_decay_amplitudes`
-/

namespace DomainsTest.Physics.SymmetricTwoStateDecay

open Matrix Complex WantedExt.Physics

/-- Positive test of `symmetricTwoState_decay_amplitudes` at `t = π` with `hbar = 1`,
`Ep = 1`, `Em = 0`, `Gp = 2`, `Gm = 0` (`M = Δ = (1 - I) / 2`): both squared amplitudes are
explicit nonzero combinations of `exp (-2 π)` and `exp (-π)`. -/
theorem decay_amplitudes_at_pi :
    let c : ℝ → Fin 2 → ℂ := fun t ↦
      ![(Complex.exp ((-1 - I) * (t : ℂ)) + 1) / 2,
        (Complex.exp ((-1 - I) * (t : ℂ)) - 1) / 2]
    ‖c Real.pi 0‖ ^ 2 = 1 / 4 * (Real.exp (-2 * Real.pi) + 1 - 2 * Real.exp (-Real.pi)) ∧
    ‖c Real.pi 1‖ ^ 2 = 1 / 4 * (Real.exp (-2 * Real.pi) + 1 + 2 * Real.exp (-Real.pi)) := by
  intro c
  have hPlus : ((1 - I) / 2 : ℂ) + (1 - I) / 2 = ↑(1 : ℝ) - I / 2 * ↑(1 : ℝ) * ↑(2 : ℝ) := by
    push_cast; ring
  have hMinus : ((1 - I) / 2 : ℂ) - (1 - I) / 2 = ↑(0 : ℝ) - I / 2 * ↑(1 : ℝ) * ↑(0 : ℝ) := by
    push_cast; ring
  have hc : ∀ t : ℝ, HasDerivAt c
      (-(I / ↑(1 : ℝ)) • (!![(1 - I) / 2, (1 - I) / 2; (1 - I) / 2, (1 - I) / 2] *ᵥ c t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((-1 - I) * (s : ℂ)))
        (Complex.exp ((-1 - I) * (t : ℂ)) * (-1 - I)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (-1 - I) * (s : ℂ)) (-1 - I) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-1 - I)
      exact h1.cexp
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ
        (-(I / ↑(1 : ℝ)) •
          (!![(1 - I) / 2, (1 - I) / 2; (1 - I) / 2, (1 - I) / 2] *ᵥ c t)) =
        ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
          ((-(I / ↑(1 : ℝ)) •
            (!![(1 - I) / 2, (1 - I) / 2; (1 - I) / 2, (1 - I) / 2] *ᵥ c t)) i) := by
      ext i
      fin_cases i <;> simp
    rw [hpi, hasFDerivAt_pi]
    intro i
    rw [← hasDerivAt_iff_hasFDerivAt]
    fin_cases i
    · have hd0 : HasDerivAt (fun s : ℝ ↦ (Complex.exp ((-1 - I) * (s : ℂ)) + 1) / 2)
          ((Complex.exp ((-1 - I) * (t : ℂ)) * (-1 - I)) / 2) t := by
        simpa using (hexp.add_const (1 : ℂ)).div_const (2 : ℂ)
      change HasDerivAt (fun s : ℝ ↦ (Complex.exp ((-1 - I) * (s : ℂ)) + 1) / 2) _ t
      refine hd0.congr_deriv ?_
      simp [c]
      ring_nf
      rw [Complex.I_sq]
      ring
    · have hd1 : HasDerivAt (fun s : ℝ ↦ (Complex.exp ((-1 - I) * (s : ℂ)) - 1) / 2)
          ((Complex.exp ((-1 - I) * (t : ℂ)) * (-1 - I)) / 2) t := by
        simpa using (hexp.sub_const (1 : ℂ)).div_const (2 : ℂ)
      change HasDerivAt (fun s : ℝ ↦ (Complex.exp ((-1 - I) * (s : ℂ)) - 1) / 2) _ t
      refine hd1.congr_deriv ?_
      simp [c]
      ring_nf
      rw [Complex.I_sq]
      ring
  have h0 : c 0 = ![1, 0] := by
    ext i
    fin_cases i <;> simp [c]
  have h := symmetricTwoState_decay_amplitudes (by norm_num : (0 : ℝ) < 1) hPlus hMinus c hc h0
    Real.pi
  rcases h with ⟨h0_sq, h1_sq⟩
  have hcos : Real.cos (((1 : ℝ) - 0) * Real.pi / 1) = -1 := by
    simp [Real.cos_pi]
  constructor
  · rw [h0_sq, hcos]
    have hmul : -((2 : ℝ) + 0) * Real.pi / 2 = -Real.pi := by ring
    rw [hmul]
    simp only [neg_zero, zero_mul, Real.exp_zero]
    ring
  · rw [h1_sq, hcos]
    have hmul : -((2 : ℝ) + 0) * Real.pi / 2 = -Real.pi := by ring
    rw [hmul]
    simp only [neg_zero, zero_mul, Real.exp_zero]
    ring

/-- Negative boundary test when the initial condition `c 0 = ![1, 0]` is dropped:
with `c t = ![0, 1]` and `M = Δ = 0` (`Ep = Em = Gp = Gm = 0`, `hbar = 1`), all other hypotheses
hold, yet `‖c 0 0‖ ^ 2 = 0 ≠ 1`. -/
theorem initial_condition_necessary :
    ∃ (c : ℝ → Fin 2 → ℂ),
      (∀ t : ℝ, HasDerivAt c (-(I / ↑(1 : ℝ)) • (!![(0 : ℂ), 0; 0, 0] *ᵥ c t)) t) ∧
      ‖c 0 0‖ ^ 2 ≠ 1 / 4 * (Real.exp (-0 * 0) + Real.exp (-0 * 0) +
        2 * Real.exp (-(0 + 0) * 0 / 2) * Real.cos ((0 - 0) * 0 / 1)) := by
  refine ⟨fun _ ↦ ![0, 1], fun t ↦ ?_, ?_⟩
  · have hzero : -(I / ↑(1 : ℝ)) • (!![(0 : ℂ), 0; 0, 0] *ᵥ (![0, 1] : Fin 2 → ℂ)) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hzero]
    exact hasDerivAt_const t _
  · norm_num

end DomainsTest.Physics.SymmetricTwoStateDecay
