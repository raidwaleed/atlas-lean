/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomWalk.OrderGaps

/-! # Short paths under time reversal -/

open MeasureTheory ProbabilityTheory MathlibExt

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- One positive step has an asymmetric law. Reversal preserves both endpoints. -/
example : IdentDistrib (fun _ : Ω => ((0 : ℝ), (1 : ℝ))) (fun _ : Ω => (0, 1)) P P := by
  have h := identDistrib_reversed_walk P 1 (fun _ _ => 1) le_rfl (fun _ => measurable_const)
    iIndepFun.of_subsingleton (fun _ _ => IdentDistrib.refl measurable_const.aemeasurable)
  simpa [Function.comp_def] using h.comp (u := fun s => (s 0, s 1))
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

/-- For two steps, the first and last positions have the same joint law in either order
of the increments. -/
example (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i j, IdentDistrib (X i) (X j) P P) :
    IdentDistrib (fun ω => (X 1 ω, X 0 ω + X 1 ω)) (fun ω => (X 0 ω, X 0 ω + X 1 ω)) P P := by
  have h := identDistrib_reversed_walk P 2 X (by decide) hm hi hd
  simpa [Function.comp_def, Fin.sum_univ_two] using h.comp (u := fun s => (s 1, s 2))
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
