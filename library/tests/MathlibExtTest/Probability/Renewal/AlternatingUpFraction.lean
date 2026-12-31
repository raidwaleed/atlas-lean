/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.AlternatingUpFraction

/-! # Regressions for the long-run fraction of up time -/

open Filter MeasureTheory ProbabilityTheory Set Reliability.AlternatingRenewal
open scoped Topology

-- The general limit, applied once.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U D : ℕ → Ω → ℝ) (hind : iIndepFun (fun n ω => (U n ω, D n ω)) P)
    (hident : ∀ n, IdentDistrib (fun ω => (U n ω, D n ω)) (fun ω => (U 0 ω, D 0 ω)) P P)
    (hU : ∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω) (hD : ∀ n, ∀ᵐ ω ∂P, 0 ≤ D n ω)
    (hiU : Integrable (U 0) P) (hiD : Integrable (D 0) P)
    (hc : 0 < (∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩
        ⋃ i, Ico (cycleEnd (fun n => U n ω) (fun n => D n ω) i)
          (cycleEnd (fun n => U n ω) (fun n => D n ω) i + U i ω)) / t)
      atTop (𝓝 ((∫ ω, U 0 ω ∂P) / ((∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P)))) :=
  (longRun_upFraction P).1 U D hind hident hU hD hiU hiD hc

-- The exponential case with rates `λ = 2` and `μ = 3`: the limit is `3 / 5`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U D : ℕ → Ω → ℝ) (hind : iIndepFun (fun n ω => (U n ω, D n ω)) P)
    (hident : ∀ n, IdentDistrib (fun ω => (U n ω, D n ω)) (fun ω => (U 0 ω, D 0 ω)) P P)
    (hu : HasLaw (U 0) (expMeasure 2) P) (hd : HasLaw (D 0) (expMeasure 3) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩
        ⋃ i, Ico (cycleEnd (fun n => U n ω) (fun n => D n ω) i)
          (cycleEnd (fun n => U n ω) (fun n => D n ω) i + U i ω)) / t)
      atTop (𝓝 (3 / (2 + 3))) :=
  (longRun_upFraction P).2.1 U D 2 3 two_pos three_pos hind hident hu hd

-- The absorbing cases.
example : volume.real (Icc (0 : ℝ) 4 ∩ Ici 0) / 4 = 1 :=
  (longRun_upFraction (Measure.dirac ())).2.2.1 4 four_pos

example : Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩ Ico 0 7) / t) atTop (𝓝 0) :=
  (longRun_upFraction (Measure.dirac ())).2.2.2 7 (by norm_num)
