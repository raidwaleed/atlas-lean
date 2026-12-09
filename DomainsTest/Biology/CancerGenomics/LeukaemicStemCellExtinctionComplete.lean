/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinctionComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter Topology intervalIntegral
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction
open WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

namespace DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinctionComplete

/-- Helper constructor for a concrete `Model` with `ρd = 1`, net division rate `b > 0`,
`α(x, A) = a / (1 + A)`, and `ω(y) = 1 / (1 + y)`. -/
private noncomputable def mkTestModel (b a : ℝ) (hb : 0 < b) (ha : 0 < a) : Model where
  ρd := 1
  b := b
  α := fun _ A => a / (1 + A)
  ω := fun y => 1 / (1 + y)
  ρd_pos := one_pos
  b_pos := hb
  α_continuousOn :=
    continuousOn_const.div (continuousOn_const.add continuousOn_snd) fun p hp =>
      ne_of_gt (by linarith [show (0 : ℝ) ≤ p.2 from hp.2])
  α_pos := fun _ _ A hA => div_pos ha (by linarith)
  α_strictAntiOn := fun _ _ A₁ hA₁ A₂ hA₂ hlt =>
    div_lt_div_of_pos_left ha (by linarith [show (0 : ℝ) ≤ A₁ from hA₁]) (by linarith)
  α_tendsto := fun _ _ => by
    have hinv : Tendsto (fun A : ℝ => (1 + A)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [div_eq_mul_inv] using hinv.const_mul a
  ω_continuousOn :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun y hy =>
      ne_of_gt (by linarith [show (0 : ℝ) ≤ y from hy])
  ω_pos := fun y hy => div_pos one_pos (by linarith)
  ω_strictAntiOn := fun y₁ hy₁ y₂ _ hlt =>
    div_lt_div_of_pos_left one_pos (by linarith [show (0 : ℝ) ≤ y₁ from hy₁]) (by linarith)
  ω_tendsto := by
    have hinv : Tendsto (fun y : ℝ => (1 + y)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [one_div] using hinv

/-- Positive test for `zeroGloballyAttractive_of_reproductionNumber_le_one` at the sharp
critical threshold `ℛ = 1` (`ρd = 1, b = 1, α(x, A) = 1 / (1 + A)`). -/
example : (mkTestModel 1 1 one_pos one_pos).ZeroGloballyAttractive := by
  refine zeroGloballyAttractive_of_reproductionNumber_le_one _ ?_
  have hR : (mkTestModel 1 1 one_pos one_pos).reproductionNumber = 1 := by
    simp [Model.reproductionNumber, Model.reproductionIntegral, mkTestModel]
  linarith

/-- Positive test for `not_zeroStable_of_one_lt_reproductionNumber` in the supercritical regime
`ℛ = 2 > 1` (`ρd = 1, b = 2, α(x, A) = 2 / (1 + A)`). -/
example : ¬ (mkTestModel 2 2 two_pos two_pos).ZeroStable := by
  refine not_zeroStable_of_one_lt_reproductionNumber _ ?_
  have hR : (mkTestModel 2 2 two_pos two_pos).reproductionNumber = 2 := by
    simp [Model.reproductionNumber, Model.reproductionIntegral, mkTestModel]
  linarith

/-- Negative boundary test: when `ℛ = 2 > 1`, global attractivity fails because the model admits
a strictly positive steady state (`Model.steadyState_threshold`). -/
example : ¬ (mkTestModel 2 2 two_pos two_pos).ZeroGloballyAttractive := by
  intro hattr
  set M := mkTestModel 2 2 two_pos two_pos
  have hR : 1 < M.reproductionNumber := by
    have : M.reproductionNumber = 2 := by
      simp [M, Model.reproductionNumber, Model.reproductionIntegral, mkTestModel]
    linarith
  obtain ⟨_, hex, _, hpos⟩ := M.steadyState_threshold
  obtain ⟨A, Ω, hss, hne⟩ := hex.mpr hR
  obtain ⟨hA_pos, _, _⟩ := hpos A Ω hss hne
  have hsol : M.IsSolution (fun _ => A) (fun x _ => Ω x) := (M.isSolution_const_iff A Ω).mpr hss
  have hlim : Tendsto (fun _ : ℝ => A) atTop (𝓝 0) := (hattr _ _ hsol).1
  have hA0 : A = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

end DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinctionComplete
