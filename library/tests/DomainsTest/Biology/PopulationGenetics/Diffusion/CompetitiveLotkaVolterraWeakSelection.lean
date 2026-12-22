/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWeakSelection
import DomainsTest.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! These tests check size-factor existence and positivity at `z = 1` for `β = M = d = 1`, `γ = 0`,
and the fixation estimate for `0 ≤ γ < β`, `M, d, z > 0`, `aₙ = d`, `bₙ = cₙ = d (n+2)/(n+1)`,
and probability-law martingale solutions started almost surely at `(z/2, z/2)`. -/

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal
open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
open DomainsTest.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
open WantedExt.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWanted

example : ∃ ψ, IsSizeFactor 1 0 1 1 ψ ∧ 0 < ψ 1 := by
  obtain ⟨ψ, hψ⟩ := (fixationProb_weakSelection (β := 1) (γ := 0) (M := 1) (d := 1)
    le_rfl zero_lt_one zero_lt_one zero_lt_one).1
  exact ⟨ψ, hψ, hψ.pos zero_lt_one (by norm_num) zero_lt_one⟩

example {β γ M d z : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M) (hd : 0 < d)
    (hz : 0 < z) (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℕ → Filtration ℝ≥0 mΩ)
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (X : ℕ → ℝ≥0 → Ω → ℝ × ℝ) :
    let b (n : ℕ) := d * (n + 2) / (n + 1)
    (∀ n, IsSolution β γ M d (b n) (b n) d (ℱ n) (μ n) (X n)) →
    (∀ n, ∀ᵐ ω ∂(μ n), X n 0 ω = ((1 / 2 : ℝ) * z, (1 - 1 / 2) * z)) →
    (fun n => (μ n).real (fixation (X n)) - 1 / 2) =O[atTop] fun n => (1 - d / b n) ^ 2 := by
  intro b hX hstart
  obtain ⟨hp, hne, ht, h₁, h₂, h₃⟩ := weakSelection_conditions_symmetricFamily hd
  obtain ⟨hex, h⟩ := fixationProb_weakSelection hγ hβ hM hd
  obtain ⟨ψ, hψ⟩ := hex
  have est := h ψ hψ ℕ atTop (fun _ => d) b b hp hne ht h₁ h₂ h₃ (1 / 2)
    (by constructor <;> norm_num) z hz Ω ℱ μ X hX hstart
  refine est.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with n hn
  have hbd : b n ≠ d := by
    intro he
    exact hn (by change 1 - d / b n = 0; rw [he, div_self hd.ne', sub_self])
  rw [weakSelectionApprox_symmetric (hp n).2.1.ne' hd.ne' hbd]
  ring
