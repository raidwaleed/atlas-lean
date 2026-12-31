/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ObservedOrderPowerLaw

open Filter Set Topology
open MathlibExt.Analysis.Numerical

-- An exact quadratic error with refinement ratio 3: the observed order is exactly 2.
example (h₁ : ℝ) (hh₁ : 0 < h₁) :
    observedOrder 3 (1 + 5 * h₁ ^ (2 : ℝ)) (1 + 5 * (3 * h₁) ^ (2 : ℝ))
      (1 + 5 * (3 ^ 2 * h₁) ^ (2 : ℝ)) = some 2 :=
  (observedOrder_of_powerLaw (f := fun h ↦ 1 + 5 * h ^ (2 : ℝ)) hh₁ (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl).2.2.2.2.1

-- A non-integer order and a negative constant: Richardson extrapolation recovers `f*`.
example (f : ℝ → ℝ) (hf : ∀ h, f h = 7 - 2 * h ^ (3 / 2 : ℝ)) :
    (7 : ℝ) = f 1 + (f 1 - f (2 * 1)) / ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) :=
  (observedOrder_of_powerLaw (fstar := 7) (C := -2) (p := 3 / 2) one_pos (by norm_num : (1 : ℝ) < 2)
    (by norm_num) (by norm_num) (by rw [hf]; ring) (by rw [hf]; ring)
    (by rw [hf]; ring)).2.2.2.2.2.1

-- Two power laws `a + C * h ^ p` with `C ≠ 0` and `p > 0` that give the same values at the
-- spacings `h₁`, `r * h₁` and `r ^ 2 * h₁`, where `h₁ > 0` and `r > 1`, have the same `p`, `a`
-- and `C`.
example {f : ℝ → ℝ} {h₁ r a C p a' C' p' : ℝ} (hh₁ : 0 < h₁) (hr : 1 < r)
    (hC : C ≠ 0) (hp : 0 < p) (hC' : C' ≠ 0) (hp' : 0 < p')
    (hf₁ : f h₁ = a + C * h₁ ^ p) (hf₂ : f (r * h₁) = a + C * (r * h₁) ^ p)
    (hf₃ : f (r ^ 2 * h₁) = a + C * (r ^ 2 * h₁) ^ p)
    (hf₁' : f h₁ = a' + C' * h₁ ^ p') (hf₂' : f (r * h₁) = a' + C' * (r * h₁) ^ p')
    (hf₃' : f (r ^ 2 * h₁) = a' + C' * (r ^ 2 * h₁) ^ p') :
    p = p' ∧ a = a' ∧ C = C' := by
  obtain ⟨-, -, -, -, ho, ha, hc⟩ := observedOrder_of_powerLaw hh₁ hr hC hp hf₁ hf₂ hf₃
  obtain ⟨-, -, -, -, ho', ha', hc'⟩ := observedOrder_of_powerLaw hh₁ hr hC' hp' hf₁' hf₂' hf₃'
  have e : p = p' := Option.some.inj (ho.symm.trans ho')
  subst e
  exact ⟨rfl, ha.trans ha'.symm, hc.trans hc'.symm⟩

-- `C ≠ 0` cannot be dropped: with `C = 0` the values are equal and no order is defined.
example : observedOrder 2 (1 + 0 * 1 ^ (1 : ℝ)) (1 + 0 * (2 * 1) ^ (1 : ℝ))
    (1 + 0 * (2 ^ 2 * 1) ^ (1 : ℝ)) = none := by
  rw [observedOrder_eq_none_iff]
  simp

-- Asymptotic range: `f h = h + h ^ 2` has leading exponent 1 and a remainder of order 2.
example : ∃ g : ℝ → ℝ, (∀ᶠ h₁ in 𝓝[>] 0, (2 : ℝ) ^ 2 * h₁ ≤ 1 ∧
      observedOrder 2 (h₁ + h₁ ^ (2 : ℝ)) (2 * h₁ + (2 * h₁) ^ (2 : ℝ))
        (2 ^ 2 * h₁ + (2 ^ 2 * h₁) ^ (2 : ℝ)) = some (g h₁)) ∧
    Tendsto g (𝓝[>] 0) (𝓝 1) := by
  have hf : ∀ h : ℝ, 0 < h → h ≤ 1 →
      h + h ^ (2 : ℝ) = 0 + 1 * h ^ (1 : ℝ) + h ^ (2 : ℝ) := by
    intro h _ _
    simp
  have hR : ∀ h : ℝ, 0 < h → h ≤ 1 → |h ^ (2 : ℝ)| ≤ 1 * h ^ (2 : ℝ) := by
    intro h hh _
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
  exact tendsto_observedOrder_of_powerLaw_add (f := fun h ↦ h + h ^ (2 : ℝ))
    (R := fun h ↦ h ^ (2 : ℝ)) one_pos (by norm_num) one_ne_zero one_pos (by norm_num) hf hR
