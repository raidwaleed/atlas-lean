/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EnsembleOptimalControlComplete
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Tests for `Domains.Biology.CancerGenomics.EnsembleOptimalControlComplete`

Positive nonzero tests for all four public theorems (`exists_isMinOn_ensembleCost`,
`tendsto_ensembleCost_of_tendsto`, `hasDerivAt_ensembleCost`,
`ae_minimum_of_isMinOn_ensembleCost`), plus a negative boundary test showing that
`exists_isMinOn_ensembleCost` fails when the positivity hypothesis `0 < Dmax` is dropped.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl
open WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

namespace DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlComplete

private noncomputable def sampleParams : Params 1 where
  r := fun _ => 1
  K := 2
  dI := fun _ => 1 / 2
  dT := fun _ => 0
  A := fun _ _ => 0
  AI := fun _ _ => 0
  f := fun _ => 1
  N₀ := 1

private lemma sampleParams_admissible : sampleParams.IsAdmissible 1 2 := by
  refine ⟨fun _ => by norm_num [sampleParams], fun _ => by norm_num [sampleParams],
    fun _ => by norm_num [sampleParams], ?_, ?_, fun _ => by norm_num [sampleParams],
    by simp [sampleParams], ⟨by norm_num [sampleParams], by norm_num [sampleParams]⟩,
    ⟨by norm_num [sampleParams], by norm_num [sampleParams]⟩⟩
  · refine ⟨fun i j _ => by simp [sampleParams], fun j => by simp [sampleParams]⟩
  · refine ⟨fun i j _ => by simp [sampleParams], fun j => by simp [sampleParams]⟩

private lemma sampleFamily_continuous :
    IsContinuousFamily (fun _ : Unit => sampleParams) :=
  ⟨continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const, continuous_const, continuous_const⟩

private noncomputable def diracUnit : ProbabilityMeasure Unit :=
  ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure⟩

private lemma contDiff_sq : ContDiff ℝ 2 (fun x : ℝ => x ^ 2) :=
  contDiff_id.pow 2

/-- Nonzero positive test for `exists_isMinOn_ensembleCost` with penalty `ℓ(x) = x²`. -/
example : ∃ D ∈ admissibleDoses 1 1,
    IsMinOn (ensembleCost (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1 (fun x => x ^ 2))
      (admissibleDoses 1 1) D :=
  exists_isMinOn_ensembleCost sampleFamily_continuous one_pos (fun _ => sampleParams_admissible)
    one_pos one_pos contDiff_sq (fun x => sq_nonneg x) diracUnit

/-- Nonzero positive test for `tendsto_ensembleCost_of_tendsto` with quadratic penalty `x²`. -/
example :
    ∃ (Dstar : ℕ → ℝ → ℝ),
      (∀ k, Dstar k ∈ admissibleDoses 1 1) ∧
      Tendsto (fun k => ensembleCost (diracUnit : Measure Unit)
          (fun _ => sampleParams) 1 1 (fun x => x ^ 2) (Dstar k)) atTop
        (𝓝 (sInf (ensembleCost (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun x => x ^ 2) '' admissibleDoses 1 1))) := by
  obtain ⟨D0, hD0_adm, hD0_min⟩ :=
    exists_isMinOn_ensembleCost sampleFamily_continuous one_pos (fun _ => sampleParams_admissible)
      one_pos one_pos contDiff_sq (fun x => sq_nonneg x) diracUnit
  have hres := tendsto_ensembleCost_of_tendsto sampleFamily_continuous one_pos
    (fun _ => sampleParams_admissible) one_pos one_pos contDiff_sq (fun x => sq_nonneg x)
    diracUnit (fun _ => diracUnit) tendsto_const_nhds (fun _ => D0)
    (fun _ => hD0_adm) (fun _ => hD0_min)
  exact ⟨fun _ => D0, fun _ => hD0_adm, hres.1⟩

private lemma zero_isAdjoint_const_one (D : ℝ → ℝ) :
    IsAdjoint 1 sampleParams 1 (fun _ => (1 : ℝ)) D
      (trajectory 1 sampleParams 1 D) (fun _ _ => 0) := by
  intro j
  have hrhs : ∀ s, adjointRHS 1 sampleParams (fun _ => (1 : ℝ))
      (trajectory 1 sampleParams 1 D s) (D s) (fun _ => 0) j = 0 := fun s => by
    simp [adjointRHS]
  refine ⟨?_, fun t _ => by simp [hrhs]⟩
  have heq : (fun s => adjointRHS 1 sampleParams (fun _ => (1 : ℝ))
      (trajectory 1 sampleParams 1 D s) (D s) (fun _ => 0) j) = fun _ => 0 := by
    funext s; exact hrhs s
  rw [heq]
  exact integrableOn_zero

/-- Nonzero positive test for `hasDerivAt_ensembleCost` with nonzero penalty `ℓ ≡ 1`,
nonzero admissible dose `D ≡ 1/2`, and nonzero variation `δ ≡ 1`. -/
example :
    HasDerivAt
      (fun ε : ℝ => ensembleCost (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
        (fun _ => (1 : ℝ)) ((fun _ => (1 / 2 : ℝ)) + ε • (fun _ => (1 : ℝ))))
      (∫ t in (0 : ℝ)..1,
        switchingFunction (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun _ => (1 / 2 : ℝ)) (fun _ _ _ => 0) t * 1) 0 := by
  have hD : (fun _ : ℝ => (1 / 2 : ℝ)) ∈ admissibleDoses 1 1 :=
    ⟨memLp_const (p := 2) (1 / 2 : ℝ),
      Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩⟩
  have hδ : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc 0 1)) :=
    memLp_const (p := 2) (1 : ℝ)
  exact hasDerivAt_ensembleCost sampleFamily_continuous one_pos
    (fun _ => sampleParams_admissible) one_pos one_pos contDiff_const
    (fun _ => zero_le_one) diracUnit hD hδ (fun _ => zero_isAdjoint_const_one _)

/-- Nonzero positive test for `ae_minimum_of_isMinOn_ensembleCost` with nonzero penalty `ℓ ≡ 1`
and nonzero optimal dose `D⋆ ≡ 1/2`. -/
example :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      (∀ v ∈ Icc (0 : ℝ) 1,
        switchingFunction (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun _ => (1 / 2 : ℝ)) (fun _ _ _ => 0) t * (1 / 2 : ℝ) ≤
        switchingFunction (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun _ => (1 / 2 : ℝ)) (fun _ _ _ => 0) t * v) ∧
      (0 < switchingFunction (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun _ => (1 / 2 : ℝ)) (fun _ _ _ => 0) t → (1 / 2 : ℝ) = 0) ∧
      (switchingFunction (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
          (fun _ => (1 / 2 : ℝ)) (fun _ _ _ => 0) t < 0 → (1 / 2 : ℝ) = 1) := by
  have hD : (fun _ : ℝ => (1 / 2 : ℝ)) ∈ admissibleDoses 1 1 :=
    ⟨memLp_const (p := 2) (1 / 2 : ℝ),
      Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩⟩
  have hmin : IsMinOn (ensembleCost (diracUnit : Measure Unit) (fun _ => sampleParams) 1 1
      (fun _ => (1 : ℝ))) (admissibleDoses 1 1) (fun _ => (1 / 2 : ℝ)) := by
    intro D' _
    change ensembleCost _ _ _ _ _ _ ≤ ensembleCost _ _ _ _ _ _
    simp [ensembleCost]
  exact ae_minimum_of_isMinOn_ensembleCost sampleFamily_continuous one_pos
    (fun _ => sampleParams_admissible) one_pos one_pos contDiff_const
    (fun _ => zero_le_one) diracUnit hD hmin (fun _ => zero_isAdjoint_const_one _)

/-- Negative boundary test: dropping the hypothesis `0 < Dmax` (`Dmax = -1`) breaks
`exists_isMinOn_ensembleCost` even though every other hypothesis holds (`Θ = Unit`,
`P` continuous and admissible (`Kmin = 1, Kmax = 2`), `T = 1 > 0`, `ℓ(x) = x²` nonnegative `C²`,
`μ = diracUnit`). -/
example : ¬ ∃ D ∈ admissibleDoses 1 (-1),
    IsMinOn (ensembleCost (diracUnit : Measure Unit) (fun _ => sampleParams) (-1) 1
      (fun x => x ^ 2)) (admissibleDoses 1 (-1)) D := by
  rintro ⟨D, hD, _⟩
  have hfalse : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), False := by
    filter_upwards [hD.2] with t ht
    linarith [ht.1, ht.2]
  have hzero : volume.restrict (Icc (0 : ℝ) 1) Set.univ = 0 := by
    have h1 := ae_iff.mp hfalse
    simp at h1
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at hzero
  norm_num at hzero

end DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlComplete
