/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.RewardPosteriorRewardUniqueStationary
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SynapticSamplingWanted WantedExt.Biology.RewardPosteriorWanted
open scoped NNReal

/-- The standard Gaussian density on `ℝ^K`, used as a structural prior. -/
private noncomputable def gaussPrior (K : ℕ) (θ : Parameters K) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (θ i)

private theorem gaussPrior_pos {K : ℕ} (θ : Parameters K) : 0 < gaussPrior K θ :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos 0 1 _ one_ne_zero

private theorem gaussPrior_integrable (K : ℕ) : Integrable (gaussPrior K) :=
  Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1

private theorem gaussPrior_integral (K : ℕ) : ∫ θ, gaussPrior K θ = 1 := by
  unfold gaussPrior
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin K => gaussianPDFReal 0 1)]
  simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]

private theorem gaussPrior_contDiff (K : ℕ) : ContDiff ℝ 2 (gaussPrior K) := by
  unfold gaussPrior gaussianPDFReal
  fun_prop

/-- For value function `1`, the reward posterior is the Gaussian prior itself. -/
private theorem rewardPosterior_gauss (K : ℕ) :
    rewardPosterior (gaussPrior K) (fun _ => 1) = gaussPrior K := by
  ext θ
  simp [rewardPosterior, posterior, gaussPrior_integral]

/-- The constant reward `1`, discounted with time constant `1`, has total discounted value `1`. -/
private theorem discounted_one :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / 1) * (1 : ℝ) = 1 := by
  simpa using integral_exp_neg_Ioi_zero

private theorem discounted_one_integrable :
    IntegrableOn (fun τ : ℝ => Real.exp (-τ / 1) * 1) (Set.Ioi (0 : ℝ)) := by
  simpa using integrableOn_exp_neg_Ioi 0

-- Constant reward and a Gaussian prior satisfy every hypothesis other than the dynamics, in every
-- dimension: at temperature one the Gaussian law is invariant, and it is the only invariant law.
private theorem gauss_stationary {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ} (hβ : 0 < β)
    (P : Parameters K → Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Parameters K)
    (κ : ℝ≥0 → Kernel (Parameters K) (Parameters K))
    (h : IsSamplingDynamics (gaussPrior K) (fun (_ : Unit) (_ : Parameters K) => 1) ()
      (fun _ => β) 1 P F X κ) :
    (∀ t, (κ t).Invariant (volume.withDensity fun θ => ENNReal.ofReal (gaussPrior K θ))) ∧
    ∀ μ : Measure (Parameters K), IsProbabilityMeasure μ → (∀ t, (κ t).Invariant μ) →
      μ = volume.withDensity fun θ => ENNReal.ofReal (gaussPrior K θ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hinv, huniq, hone⟩ :=
    reward_unique_stationary (fun _ : Parameters K => Measure.dirac ()) (fun _ _ => 1)
      (fun _ => inferInstance) 1 one_pos (fun _ => ae_of_all _ fun _ => discounted_one_integrable)
      (fun _ => integrable_const _) (gaussPrior K) (fun _ => 1)
      (fun _ => by simp only [discounted_one, integral_dirac]) (fun _ => one_pos)
      (gaussPrior_integrable K) (gaussPrior_integral K)
      (fun θ => by simpa using gaussPrior_pos θ) (by simpa using gaussPrior_integrable K)
      (by simpa using gaussPrior_contDiff K) 2 two_pos (fun _ => one_le_two) β 1 hβ one_pos
      (Or.inl rfl) P F X κ (by rwa [rewardPosterior_gauss])
  obtain ⟨-, -, hlaw⟩ := hone rfl
  rw [rewardPosterior_gauss] at hinv huniq hlaw
  rw [hlaw] at hinv huniq
  exact ⟨hinv, huniq⟩

/-- The constant process on the one-point parameter space `ℝ^0`. -/
private theorem pointDynamics (β : ℝ) :
    IsSamplingDynamics (gaussPrior 0) (fun (_ : Unit) (_ : Parameters 0) => 1) ()
      (fun _ => β) 1 (fun _ => Measure.dirac ()) (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (fun _ _ => 0) (fun _ => Kernel.id) where
  markovKernel _ := inferInstance
  zero := rfl
  comp _ _ := (Kernel.id_comp _).symm
  probability _ := inferInstance
  adapted _ := stronglyMeasurable_const
  continuous _ := ae_of_all _ fun _ => continuous_const
  initial θ := ae_of_all _ fun _ => Subsingleton.elim _ θ
  law θ t := by
    rw [Measure.map_const, Kernel.id_apply, Subsingleton.elim θ 0]
    simp
  markov θ s t f hf hb := by
    rw [condExp_const (Filtration.le _ s)]
    refine ae_of_all _ fun ω => ?_
    simp [Kernel.id_apply, integral_dirac' _ _ hf.stronglyMeasurable]
  martingale θ f hf hc := by
    have h0 : (fun (t : ℝ≥0) (_ : Unit) => f 0 - f 0 - ∫ _u in (0 : ℝ)..(t : ℝ),
        samplingGenerator (gaussPrior 0) (fun (_ : Unit) (_ : Parameters 0) => 1) ()
          (fun _ => β) 1 f 0) = 0 := by
      ext t ω
      simp [samplingGenerator]
    rw [h0]
    exact martingale_zero _ _ _

-- All hypotheses hold together, dynamics included, on the one-point parameter space.
example : ∃ μ : Measure (Parameters 0), IsProbabilityMeasure μ ∧ (Kernel.id).Invariant μ ∧
    μ = volume.withDensity fun θ => ENNReal.ofReal (gaussPrior 0 θ) := by
  obtain ⟨-, huniq⟩ := gauss_stationary one_pos _ _ _ _ (pointDynamics 1)
  have hd : (Kernel.id).Invariant (Measure.dirac (0 : Parameters 0)) := by
    simp [Kernel.Invariant]
  exact ⟨Measure.dirac 0, inferInstance, hd, huniq _ inferInstance fun _ => hd⟩

-- Two invariant probability laws of the one-synapse Gaussian dynamics agree.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Parameters 1 → Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Parameters 1)
    (κ : ℝ≥0 → Kernel (Parameters 1) (Parameters 1))
    (h : IsSamplingDynamics (gaussPrior 1) (fun (_ : Unit) (_ : Parameters 1) => 1) ()
      (fun _ => 3) 1 P F X κ) (μ ν : Measure (Parameters 1)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ t, (κ t).Invariant μ) (hν : ∀ t, (κ t).Invariant ν) :
    μ = ν := by
  obtain ⟨-, huniq⟩ := gauss_stationary three_pos P F X κ h
  exact (huniq μ inferInstance hμ).trans (huniq ν inferInstance hν).symm

-- The goal likelihood splits its mass between the two outcomes according to `V / Z_V`.
example (θ : Parameters 2) : rewardLikelihood (fun _ => 1) 4 true θ = 1 / 4 ∧
    rewardLikelihood (fun _ => 1) 4 false θ = 3 / 4 := by
  norm_num [rewardLikelihood]

-- Only strictly positive parameters are functional synapses.
example : functionalSynapses ![(1 : ℝ), 0, -2] = {0} := by
  ext i
  fin_cases i <;> simp [functionalSynapses]
