/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.AdjustedWinner
import Mathlib.Tactic

/-!
# Tests for the adjusted winner procedure

Three goods; party `A` gives them the points `50, 30, 20` and party `B` the points `20, 30, 50`.

* `ratio`: good `0` has ratio `50/20 = 5/2` for `A` over `B`; for points `1, 0` over `0, 1`,
  good `0` has ratio `⊤`.
* `transfer`: `A` starts with goods `0` and `1` (the tie on good `1` goes to `A`) and gives good
  `1` first; the phase stops there with `A` keeping half of good `1`.
* `adjustedWinner_spec`: on this instance, with `lA = [1, 0]` (increasing ratio `1, 5/2`) and
  `lB = [2]`, the four guarantees hold.
* Edge example (the requirement that `lA` lists every good that `A` gets first cannot be dropped):
  with `lA = []`, which does not list `A`'s goods, `adjustedWinner` returns the first assignment,
  worth `80` points to `A` and `50` to `B`, so it is not equitable.
-/

open MathlibExt.GameTheory.FairDivision.AdjustedWinner

private abbrev pa : Fin 3 → ℝ := ![50, 30, 20]
private abbrev pb : Fin 3 → ℝ := ![20, 30, 50]

example : ratio pa pb 0 = ((5 / 2 : ℝ) : WithTop ℝ) := by
  norm_num [ratio]

example : ratio (![1, 0] : Fin 2 → ℝ) ![0, 1] 0 = ⊤ := by
  simp [ratio]

example : transfer pa pb [1, 0] (fun g => if pb g ≤ pa g then 1 else 0) 1 = 1 / 2 := by
  simp [transfer, Fin.sum_univ_three, Function.update_apply]
  norm_num

example : let s := adjustedWinner pa pb [1, 0] [2]
    (∀ g, s g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, pa g * s g = ∑ g, pb g * (1 - s g) ∧
      50 ≤ ∑ g, pa g * s g ∧ 50 ≤ ∑ g, pb g * (1 - s g) ∧
      (¬ ∃ s' : Fin 3 → ℝ, (∀ g, s' g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, pa g * s g ≤ ∑ g, pa g * s' g ∧
        ∑ g, pb g * (1 - s g) ≤ ∑ g, pb g * (1 - s' g) ∧
        (∑ g, pa g * s g < ∑ g, pa g * s' g ∨ ∑ g, pb g * (1 - s g) < ∑ g, pb g * (1 - s' g))) ∧
      {g | 0 < s g ∧ s g < 1}.Subsingleton :=
  adjustedWinner_spec pa pb (fun g => by fin_cases g <;> norm_num)
    (fun g => by fin_cases g <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) [1, 0] [2]
    (fun g => by fin_cases g <;> norm_num) (fun g => by fin_cases g <;> norm_num)
    (by decide) (by decide) (by norm_num [ratio]) (by simp)

example : ∑ g, pa g * adjustedWinner pa pb [] [2] g ≠
    ∑ g, pb g * (1 - adjustedWinner pa pb [] [2] g) := by
  simp [adjustedWinner, transfer, Fin.sum_univ_three]
  norm_num
