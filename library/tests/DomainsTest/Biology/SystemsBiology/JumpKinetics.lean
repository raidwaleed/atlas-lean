/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.JumpKinetics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Checks for the coupled thinning rule and pathwise uniqueness -/

open Domains.Biology.SystemsBiology.JumpKinetics MeasureTheory Filter
open scoped NNReal

namespace DomainsTest.Biology.SystemsBiology.JumpKinetics

noncomputable section

private def rates (x : State 1) (_ : Fin 1) : ℝ := x 0

-- For rates two and one the midpoint belongs to the common band; only the path with
-- rate two fires at the right endpoint. The left endpoint is excluded.
example : fires rates (fun _ => 2) (fun _ => 1) (1 / 2) 0 ∧
    fires rates (fun _ => 1) (fun _ => 2) (1 / 2) 0 ∧
    fires rates (fun _ => 2) (fun _ => 1) 1 0 ∧
    ¬fires rates (fun _ => 1) (fun _ => 2) 1 0 ∧
    ¬fires rates (fun _ => 2) (fun _ => 1) 0 0 := by
  norm_num [fires, rates, totalRate, min_def, max_def]

-- Equal input states recover the single-process cumulative thinning convention.
example {D R : ℕ} (w : State D → Fin R → ℝ) (x : State D) (r : Fin R) (z : ℝ) :
    fires w x x z r ↔
      (∑ j ∈ Finset.Iio r, w x j) < z * ∑ j, w x j ∧
      z * (∑ j, w x j) ≤ (∑ j ∈ Finset.Iio r, w x j) + w x r := by
  simp [fires, totalRate]

private def path (_ : Unit) (_ : ℝ≥0) : State 1 := fun _ => 3
private def S (_ _ : Fin 1) : ℤ := 1
private def w (_ : State 1) (_ : Fin 1) : ℝ := 0

private theorem bounds : Bounds S w (fun _ => 1) 1 0 1 1 0 1 0 0 := by
  simp [Bounds, speciesDrift, S, w]
  intros
  constructor <;> positivity

private theorem solves : JumpEquation S w 0 (path ()) (path ()) := by
  refine ⟨IsCadlag.const, fun t i => ?_⟩
  simp [IntegrableOn, path]

private def history : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
  Filtration.const _ _ le_rfl

-- A zero-rate network with positive initial count has no marks or jumps.
example : Coupled (Measure.dirac ()) history S w (fun _ => 0) path path := by
  refine ⟨fun _ => ⟨measurable_const, measurable_const⟩, fun _ _ _ _ => measurable_const,
    Eventually.of_forall fun _ _ _ _ _ => ⟨0, by simp⟩,
    Eventually.of_forall fun _ => ⟨solves, solves⟩, ?_⟩
  intro t H _
  simp [totalRate, w]

-- Every other coupled solution with this initial count has the same entire trajectory.
example (Y : Unit → ℝ≥0 → State 1) (h : Coupled (Measure.dirac ()) history S w (fun _ => 0) Y path)
    (h₀ : ∀ᵐ ω ∂(Measure.dirac ()), Y ω 0 = path ω 0) :
    ∀ᵐ ω ∂(Measure.dirac ()), ∀ t, Y ω t = path ω t :=
  pathwise_uniqueness (Measure.dirac ()) history S w _ _ _ _ _ _ _ _ _
    (fun _ _ => le_rfl) bounds _ _ _ h h₀

end

end DomainsTest.Biology.SystemsBiology.JumpKinetics
