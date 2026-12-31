/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.HiCTADBoundaryScanChiSquare
import Mathlib.Probability.Independence.InfinitePi

/-! # Scan at a rounded one-third boundary with non-centred, non-unit variance data -/

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Omics.HiCTADBoundaryScan
open WantedExt.Biology.HiCTADBoundaryScanWanted

private noncomputable abbrev sample := Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 3 4)

local instance instChiSquareTwo : IsProbabilityMeasure (chiSquareMeasure 2) :=
  isProbabilityMeasure_chiSquareMeasure (by decide)

-- For n < 3 the boundary is zero. Only the limiting proportion matters.
example :
    TendstoInDistribution
      (fun n x => 2 * scanStatistic x n ⌊(1 / 3 : ℝ) * n⌋₊ 4)
      atTop id (fun _ => sample) (chiSquareMeasure 2) := by
  have h (p : ℕ × ℕ) : HasLaw (Function.eval p) (gaussianReal 3 4) sample :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => gaussianReal 3 4) p).hasLaw
  have hv : variance (Function.eval (1, 1)) sample = 4 := by
    rw [(h _).variance_eq, variance_id_gaussianReal]
    norm_num
  have hlim := tendstoInDistribution_two_mul_scanStatistic sample (t := 1 / 3) (by norm_num)
    (by norm_num) (fun p => Function.eval p) (fun p => measurable_pi_apply p)
    (iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id))
    (fun p => (h p).identDistrib (h _)) ((h _).memLp (memLp_id_gaussianReal' 2 (by simp)))
    (by rw [hv]; norm_num) (fun n => ⌊(1 / 3 : ℝ) * n⌋₊)
    ((tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
      tendsto_natCast_atTop_atTop) (chiSquareMeasure 2) id ⟨aemeasurable_id, Measure.map_id⟩
  rw [hv] at hlim
  exact hlim
