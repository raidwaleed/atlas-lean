/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Unimolecular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Stationary means for a scalar network with unit immigration and degradation -/

open Matrix MeasureTheory Filter Topology
open WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted

noncomputable section

private def A : Matrix (Fin 1) (Fin 1) ℝ := -1
private def b : Fin 1 → ℝ := fun _ => 1

-- Set point 3: one unit comes from immigration, two from actuation.
example : limZ1 A b 3 1 1 0 = 2 := by
  norm_num [limZ1, A, b, Matrix.neg_mulVec]

-- Doubling the actuator gain halves the required controller population.
example : limZ1 A b 3 1 2 0 = 1 := by
  norm_num [limZ1, A, b, Matrix.neg_mulVec]

example : limX A b 2 1 0 = 3 := by
  norm_num [limX, A, b, Matrix.neg_mulVec]

-- One species: immigration at rate 1, death at rate `x`.
private def bd : OpenLoop 0 2 where
  ζ := ![fun _ => 1, fun _ => -1]
  prop := ![fun _ => 1, fun x => x 0]
  prop_nonneg j x := by fin_cases j <;> simp
  admissible j x h i := by
    fin_cases i
    fin_cases j
    · simp; omega
    · simp at h ⊢; omega

private lemma up (x : Fin 1 → ℕ) : bd.Step x (fun _ => x 0 + 1) :=
  ⟨0, by simp [bd], by funext i; fin_cases i; simp [bd, shift]⟩

private lemma down (x : Fin 1 → ℕ) (n : ℕ) (h : x 0 = n + 1) : bd.Step x (fun _ => n) :=
  ⟨1, by simp [bd, h]; positivity, by funext i; fin_cases i; simp [bd, shift, h]⟩

private lemma toZero (n : ℕ) : Relation.ReflTransGen bd.Step (fun _ => n) (fun _ => 0) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .head (down _ n rfl) ih

private lemma ofZero (n : ℕ) : Relation.ReflTransGen bd.Step (fun _ => 0) (fun _ => n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .tail ih (up _)

private abbrev W : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private abbrev w0 : Fin 2 → ℝ := ![1, 0]

private lemma hA : bd.stoichMatrix * W = !![(-1 : ℝ)] := by
  ext i j; fin_cases i; fin_cases j
  simp [OpenLoop.stoichMatrix, bd, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hb : bd.stoichMatrix *ᵥ w0 = ![(1 : ℝ)] := by
  ext i; fin_cases i
  simp [OpenLoop.stoichMatrix, bd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hAi : (!![(-1 : ℝ)])⁻¹ = !![(-1 : ℝ)] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

-- Check all the hypotheses with `μ = 3`, `θ = η = k = 1` on the whole of `ℕ`.
example :
    IsErgodic (closedLoopRate bd 3 1 1 1 0) (Set.univ ×ˢ Set.univ) ∧
    ∀ x₀ ∈ (Set.univ ×ˢ Set.univ : Set ((Fin 1 → ℕ) × ℕ × ℕ)), ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) (Y : ℕ → Ω → (Fin 1 → ℕ) × ℕ × ℕ) (E : ℕ → Ω → ℝ),
      IsJumpHold (closedLoopRate bd 3 1 1 1 0) P Y E → (∀ᵐ ω ∂P, Y 0 ω = x₀) →
      Tendsto (fun t => ∫ ω, ((stateAt (closedLoopRate bd 3 1 1 1 0) Y E ω t).1 0 : ℝ) ∂P)
        atTop (𝓝 3) ∧
      Tendsto (fun t => ∫ ω, ((stateAt (closedLoopRate bd 3 1 1 1 0) Y E ω t).2.1 : ℝ) ∂P)
        atTop (𝓝 2) := by
  have h := isErgodic_and_tendsto_of_unimolecular (𝒮 := Set.univ) bd ⟨fun _ => 0, trivial⟩
    (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (fun x _ y _ => by
      have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
      have hy : y = fun _ => y 0 := by funext i; fin_cases i; rfl
      rw [hx, hy]; exact (toZero _).trans (ofZero _))
    W w0 (fun j => by fin_cases j <;> simp)
    (fun j x _ => by fin_cases j <;> simp [bd, W, w0])
    (by
      rw [hA]; intro z v hv hz
      have h0 := congrFun hz 0
      simp [Matrix.mulVec, dotProduct] at h0
      have hv0 : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i; exact h)
      have : z = -1 := by
        have : (z + 1) * v 0 = 0 := by linear_combination -h0
        rcases mul_eq_zero.mp this with h | h
        · linear_combination h
        · exact absurd h hv0
      rw [this]; norm_num)
    0 (by rw [hA, hAi]; simp) (μ := 3) (θ := 1) (by norm_num) (by norm_num)
    ⟨1/2, by norm_num, fun _ => 1, fun _ => one_pos, by
      rw [hA]; intro j; fin_cases j
      simp [Matrix.vecMul, dotProduct]; norm_num, by
      rw [hb]; simp [dotProduct]; norm_num⟩
    (η := 1) (k := 1) one_pos one_pos
  refine ⟨h.1, fun x₀ hx Ω _ P Y E hY h₀ => ?_⟩
  obtain ⟨h1, -, h3⟩ := h.2 x₀ hx Ω P Y E hY h₀
  refine ⟨by simpa using h1, ?_⟩
  have hz : limZ1 (bd.stoichMatrix * W) (bd.stoichMatrix *ᵥ w0) 3 1 1 0 = 2 := by
    rw [hA, hb, limZ1, hAi]; simp [Matrix.mulVec, dotProduct]; norm_num
  rwa [hz] at h3

end
