/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace Domains.Biology.Epidemiology.ThreeStageHIV

open Filter MeasureTheory

local notation "ν" => (volume.restrict (Set.Ioi (0 : ℝ)))
local notation "AgeL1" => (Lp ℝ 1 ν)

/-- **Nonnegative population states.** A state is a susceptible population $S\ge 0$
and three stage-age densities $i_j\in L^1((0,\infty);\mathbb R)$, each nonnegative
almost everywhere. The space has the product norm topology; the three fixed zero
boundary coordinates of the ambient Cauchy problem are suppressed. -/
abbrev Phase :=
  { x : ℝ × (Fin 3 → AgeL1) //
    0 ≤ x.1 ∧ ∀ j : Fin 3, ∀ᵐ a ∂ν, 0 ≤ x.2 j a }

end Domains.Biology.Epidemiology.ThreeStageHIV
