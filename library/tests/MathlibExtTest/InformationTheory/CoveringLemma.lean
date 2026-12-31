/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CoveringLemma

/-!
# Test for the covering lemma

* For independent variables the mutual information is `0`, so the lemma applies at every rate
  `R > 0`.
-/

open InformationTheory MeasureTheory Filter Topology
open scoped ENNReal

example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      ∀ n M : ℕ, (2 : ℝ) ^ (n * R) ≤ M →
        ∀ F : Set ((Fin n → X) × (Fin n → Y)), MeasurableSet F →
          (Measure.pi fun _ : Fin n => P.prod Q) {w | (fun i => (w i).1, fun i => (w i).2) ∈ F} ≤
            ((Measure.pi fun _ : Fin n => P).prod
              (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin n => Q))
                {w | ∃ m, (w.1, w.2 m) ∈ F} + δ n := by
  have h1 : (P.prod Q).map Prod.fst = P := by simp [Measure.map_fst_prod]
  have h2 : (P.prod Q).map Prod.snd = Q := by simp [Measure.map_snd_prod]
  have h := covering_lemma (P.prod Q) (R := R) (by simp [measureMutualInformation, h1, h2, hR])
  rwa [h1, h2] at h
