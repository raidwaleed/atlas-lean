/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.InvestorTypeMasses
import Mathlib.Tactic.NormNum

open Domains.Economics.Finance.OverTheCounterSearch InvestorType
open Set Filter Topology Real

/-- All investors may start high or all may start low, at any interior supply. -/
example (p : Parameters) (hs : (p.supply : ℝ) ∈ Ioo 0 1) (hl : 0 < (p.contactRate : ℝ))
    (hr : 0 < (p.marketmakerRate : ℝ)) (hu : 0 < (p.upRate : ℝ)) (hd : 0 < (p.downRate : ℝ))
    (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ μ, IsInvestorTypeMasses p μ ∧ μ lo 0 + μ ln 0 = a ∧
      Tendsto (fun t => μ lo t + μ ln t) atTop
        (𝓝 ((p.downRate : ℝ) / ((p.upRate : ℝ) + p.downRate))) := by
  let s : ℝ := p.supply
  let y : InvestorType → ℝ
    | ho => (1 - a) * s
    | hn => (1 - a) * (1 - s)
    | lo => a * s
    | ln => a * (1 - s)
  have hb (i) : y i ∈ Icc 0 1 := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := p.supply.property
    rcases ha with rfl | rfl <;> cases i <;> simp [y, mem_Icc] <;> constructor <;>
      linarith [hs'.1, hs'.2]
  obtain ⟨_, _, _, hsol⟩ := exists_unique_steadyState_and_convergence p hs hl hr hu hd
  obtain ⟨μ, hμ, h0, _, _⟩ := hsol y hb (by dsimp [y]; ring) (by dsimp [y, s]; ring)
  refine ⟨μ, hμ, ?_, (hμ.low_mass_converges hu hd).2⟩
  rw [h0, h0]
  dsimp [y]
  ring

/-- The frozen equation allows the initial owner mass to exceed the frozen low mass. -/
example : ∃ z : ℝ → ℝ, z 0 = 1 ∧ ∀ t ≥ 0, |z t - (√20 - 4) / 4| ≤ exp (-t) := by
  have h := investor_frozen_solution_estimate (1 / 2) 1 1 1 1 (by norm_num)
    one_pos one_pos one_pos one_pos
  obtain ⟨z, hz, _, hb⟩ := (h.2 0 (by norm_num)).2.2 1 (by norm_num)
  refine ⟨z, hz.1, fun t ht => ?_⟩
  have h' := (hb t ht).2.1.trans (hb t ht).2.2
  norm_num [max_def] at h' ⊢
  exact h'
