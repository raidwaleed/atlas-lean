/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RandomReshufflingComplete
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

namespace CSLibExtTest.MachineLearning.RandomReshufflingComplete

open scoped ENNReal
open RandomReshuffling

/-- Positive nonzero test for `epoch_iteration`: for `n = 3` quadratic components on `ℝ¹`,
`T = 2` epochs, `γ = 1 / 2`, `x₀ = ![0]`, epoch `t = 1`, history `![1]`, and next order
`σ = Equiv.swap 0 1`, the conditional probability is `(3! : ℝ≥0∞)⁻¹ = 6⁻¹`. -/
example :
    let f : Fin 3 → (Fin 1 → ℝ) → ℝ := fun k x => (x 0 - (k : ℝ)) ^ 2
    have hf : ∀ k, Differentiable ℝ (f k) := fun k => by
      exact (((differentiable_apply (0 : Fin 1)).sub (differentiable_const (k : ℝ))).pow 2)
    let orders : PMF (Fin 2 → Equiv.Perm (Fin 3)) :=
      PMF.map Prod.fst
        (Cslib.MachineLearning.randomReshuffling f hf (1 / 2) (by norm_num) ![0] 2).val.law
    let t : Fin 2 := 1
    let past := fun ω : Fin 2 → Equiv.Perm (Fin 3) => orderPrefix 3 2 ω t.castSucc
    let history : Fin t.val → Equiv.Perm (Fin 3) := fun _ => Equiv.refl (Fin 3)
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    PMF.map (fun ω => (past ω, ω t)) orders (history, σ) / PMF.map past orders history =
      (6 : ℝ≥0∞)⁻¹ := by
  intro f hf orders t past history σ
  have hpos : 0 < PMF.map past orders history := by
    classical
    rw [PMF.map_apply]
    let ω₀ : Fin 2 → Equiv.Perm (Fin 3) := fun _ => Equiv.refl (Fin 3)
    have hterm : (0 : ℝ≥0∞) < if history = past ω₀ then orders ω₀ else 0 := by
      have hpast : history = past ω₀ := by
        funext j
        rfl
      simp only [hpast, ↓reduceIte]
      rw [PMF.map_apply]
      let epoch :=
        (Cslib.MachineLearning.randomReshuffling f hf (1 / 2) (by norm_num) ![0] 2).val.epoch
      let xs₀ : Fin 3 → Fin 1 → ℝ :=
        Fin.induction (![0] : Fin 1 → ℝ) (fun s x => epoch x (ω₀ s) (Fin.last 3))
      let ys₀ : Fin 2 → Fin 4 → Fin 1 → ℝ := fun s => epoch (xs₀ s.castSucc) (ω₀ s)
      have hsingle : (0 : ℝ≥0∞) <
          (if ω₀ = (ω₀, xs₀, ys₀).1 then
            (Cslib.MachineLearning.randomReshuffling f hf (1 / 2) (by norm_num) ![0] 2).val.law
              (ω₀, xs₀, ys₀)
          else 0) := by
        simp only [↓reduceIte]
        rw [Cslib.MachineLearning.randomReshuffling_law_apply]
        have hcond : xs₀ 0 = ![0] ∧ ∀ s : Fin 2,
            ys₀ s = epoch (xs₀ s.castSucc) (ω₀ s) ∧ xs₀ s.succ = ys₀ s (Fin.last 3) :=
          ⟨Fin.induction_zero _ _, fun s => ⟨rfl, Fin.induction_succ _ _ s⟩⟩
        split_ifs with h
        · rw [ENNReal.inv_pos]
          exact ENNReal.natCast_ne_top _
        · exact absurd hcond h
      refine lt_of_lt_of_le hsingle ?_
      convert le_tsum (α := ℝ≥0∞)
        (fun a => if ω₀ = a.1 then
          (Cslib.MachineLearning.randomReshuffling f hf (1 / 2) (by norm_num) ![0] 2).val.law a
        else 0) (ω₀, xs₀, ys₀)
    refine lt_of_lt_of_le hterm ?_
    convert le_tsum (α := ℝ≥0∞) (fun a => if history = past a then orders a else 0) ω₀
  have h := epoch_iteration 3 1 2 f hf (1 / 2) (by norm_num) ![0] t history hpos σ
  rw [h]
  norm_num [Nat.factorial]

/-- Negative boundary test: keeping the same `n = 3`, `T = 2`, `t = 1`, `history = ![1]`, and
`σ = Equiv.swap 0 1`, replacing ONLY the random reshuffling order law with a deterministic
(non-reshuffling) constant-order law `orders' = PMF.pure (fun _ => 1)` still gives
`0 < PMF.map past orders' history`, yet the conditional probability of `σ` is `0 ≠ 6⁻¹`. -/
example :
    let orders' : PMF (Fin 2 → Equiv.Perm (Fin 3)) := PMF.pure (fun _ => Equiv.refl (Fin 3))
    let t : Fin 2 := 1
    let past := fun ω : Fin 2 → Equiv.Perm (Fin 3) => orderPrefix 3 2 ω t.castSucc
    let history : Fin t.val → Equiv.Perm (Fin 3) := fun _ => Equiv.refl (Fin 3)
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    0 < PMF.map past orders' history ∧
      PMF.map (fun ω => (past ω, ω t)) orders' (history, σ) / PMF.map past orders' history ≠
        (Nat.factorial 3 : ℝ≥0∞)⁻¹ := by
  intro orders' t past history σ
  have hpast : past (fun _ => Equiv.refl (Fin 3)) = history := by
    funext j; rfl
  have hden : PMF.map past orders' history = 1 := by
    rw [PMF.map_apply, tsum_eq_single (fun _ => Equiv.refl (Fin 3))]
    · simp [orders', hpast]
    · intro ω hω
      simp [orders', hω]
  have hnum : PMF.map (fun ω => (past ω, ω t)) orders' (history, σ) = 0 := by
    have hne : σ ≠ Equiv.refl (Fin 3) := by
      intro h
      have := Equiv.congr_fun h (0 : Fin 3)
      simp [σ] at this
    rw [PMF.map_apply, tsum_eq_single (fun _ => Equiv.refl (Fin 3))]
    · simp [hne]
    · intro ω hω
      simp [orders', hω]
  refine ⟨by rw [hden]; exact zero_lt_one, ?_⟩
  rw [hnum, hden, ENNReal.zero_div]
  have hpos : (0 : ℝ≥0∞) < (Nat.factorial 3 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact ne_of_lt hpos

end CSLibExtTest.MachineLearning.RandomReshufflingComplete
