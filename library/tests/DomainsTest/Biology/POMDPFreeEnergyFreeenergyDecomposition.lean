/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.POMDPFreeEnergyFreeenergyDecomposition

/-!
# Tests of the free-energy decomposition of a POMDP generative model

The model has two hidden states, two outcomes, two policies and two time steps, with uniform
categorical laws and `Dir(2, 2)` likelihood columns, whose logarithmic moments are finite. The
tests evaluate the decomposition for a model with observations, for a model without
observations, whose uniform belief has free energy zero and is a minimizer, and for a belief
with zero masses.
-/

namespace DomainsTest.Biology.POMDPFreeEnergyFreeenergyDecomposition

open MeasureTheory ProbabilityTheory InformationTheory
open WantedExt.Biology.POMDPFreeEnergyWanted
open MathlibExt.Probability.FiniteDist (IsDist)
open Cslib.MachineLearning.Variational (kl)

/-- The logarithm of an entry is integrable under `Dir(2, 2)`: its absolute value is at most the
reciprocal of the entry, which is integrable by conjugacy with one parameter lowered to `1`. -/
private theorem integrable_log_dirichlet (i : Fin 2) :
    Integrable (fun θ : Fin 2 → ℝ => Real.log (θ i))
      (dirichletMeasure fun _ : Fin 2 => (2 : ℝ)) := by
  have hα : ∀ j, (0 : ℝ) < if j = i then 1 else 2 := fun j => by split_ifs <;> norm_num
  have := isProbabilityMeasure_dirichletMeasure hα
  have hconj := withDensity_prod_pow_dirichletMeasure hα (Pi.single i 1)
  have hsum : (fun j => (if j = i then (1 : ℝ) else 2) + ((Pi.single i 1 : Fin 2 → ℕ) j : ℝ)) =
      fun _ => 2 := by
    funext j
    by_cases h : j = i <;> simp [h, one_add_one_eq_two]
  have hprod : ∀ θ : Fin 2 → ℝ,
      ∏ j, ENNReal.ofReal (θ j) ^ (Pi.single i 1 : Fin 2 → ℕ) j = ENNReal.ofReal (θ i) := by
    intro θ
    fin_cases i <;> simp [Fin.prod_univ_two]
  simp only [hsum, hprod] at hconj
  have hinv : Integrable (fun θ : Fin 2 → ℝ => (θ i)⁻¹)
      (dirichletMeasure fun _ : Fin 2 => (2 : ℝ)) := by
    have hpos : 0 < multiBeta (fun _ : Fin 2 => (2 : ℝ)) /
        multiBeta fun j => if j = i then (1 : ℝ) else 2 :=
      div_pos (multiBeta_pos (fun _ => two_pos) two_ne_zero) (multiBeta_pos hα two_ne_zero)
    rw [← integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
      ← hconj, integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [ae_dirichletMeasure fun j => if j = i then (1 : ℝ) else 2] with θ hθ
    rw [ENNReal.toReal_ofReal (hθ.1 i).le, smul_eq_mul, mul_inv_cancel₀ (hθ.1 i).ne']
  refine hinv.mono' (Real.measurable_log.comp (measurable_pi_apply i)).aestronglyMeasurable ?_
  filter_upwards [ae_dirichletMeasure fun _ : Fin 2 => (2 : ℝ)] with θ hθ
  have h1 : θ i ≤ 1 :=
    hθ.2 ▸ Finset.single_le_sum (f := θ) (fun j _ => (hθ.1 j).le) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hθ.1 i).le h1)]
  linarith [Real.one_sub_inv_le_log_of_pos (hθ.1 i)]

private theorem isDist_half : IsDist (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
  ⟨fun _ => by norm_num, by norm_num⟩

private theorem isDist_point : IsDist (![1, 0] : Fin 2 → ℝ) :=
  ⟨fun i => by fin_cases i <;> norm_num, by simp⟩

/-- Uniform laws on two states, two policies and two times, with `t` observations of outcome
`0`. -/
private noncomputable def agent (t : ℕ) (ht : t ≤ 2) : Model 1 1 1 1 where
  α _ _ := 2
  initial _ := 1 / 2
  policy _ := 1 / 2
  transition _ _ _ _ := 1 / 2
  t := t
  ht := ht
  observations _ := 0
  hα _ _ := two_pos
  hInitial := isDist_half
  hPolicy := isDist_half
  hTransition _ _ _ := isDist_half
  hInitialPos _ := by norm_num
  hPolicyPos _ := by norm_num
  hTransitionPos _ _ _ _ := by norm_num

private theorem isProbabilityMeasure_column :
    IsProbabilityMeasure (dirichletMeasure fun _ : Fin 2 => (2 : ℝ)) :=
  isProbabilityMeasure_dirichletMeasure fun _ => two_pos

private theorem isProbabilityMeasure_prior (t : ℕ) (ht : t ≤ 2) :
    IsProbabilityMeasure (likelihoodPrior (agent t ht)) := by
  have := isProbabilityMeasure_column
  unfold likelihoodPrior agent
  infer_instance

private theorem integrable_log_entry (t : ℕ) (ht : t ≤ 2) (s o : Fin 2) :
    Integrable (fun A : Likelihood 1 1 => Real.log (A s o)) (likelihoodPrior (agent t ht)) := by
  have := isProbabilityMeasure_column
  exact (measurePreserving_eval (fun _ : Fin 2 => dirichletMeasure fun _ : Fin 2 => (2 : ℝ))
    s).integrable_comp_of_integrable (integrable_log_dirichlet o)

/-- The belief that keeps the matrix prior, with policy law `p` and state law `r` at every
time. -/
private noncomputable def belief (t : ℕ) (ht : t ≤ 2) {p r : Fin 2 → ℝ} (hp : IsDist p)
    (hr : IsDist r) : MeanField (agent t ht) where
  matrixDensity _ := 1
  policy := p
  state _ _ := r
  hMatrixMeasurable := measurable_const
  hMatrixNonneg _ := zero_le_one
  hMatrixMass := by
    have := isProbabilityMeasure_prior t ht
    simp
  hPolicy := hp
  hState _ _ := hr
  hMatrixLog := by simp
  hLikelihoodLog _ s := by
    simpa using! integrable_log_entry t ht s 0

private theorem matrixPosterior_belief (t : ℕ) (ht : t ≤ 2) {p r : Fin 2 → ℝ} (hp : IsDist p)
    (hr : IsDist r) : matrixPosterior (belief t ht hp hr) = likelihoodPrior (agent t ht) := by
  simp [matrixPosterior, belief]

/-- Keeping the matrix prior leaves only the policy and state terms. -/
private theorem freeEnergy_belief (t : ℕ) (ht : t ≤ 2) {p r : Fin 2 → ℝ} (hp : IsDist p)
    (hr : IsDist r) :
    freeEnergy (belief t ht hp hr) = kl p (fun _ => 1 / 2) +
      ∑ π, p π * policyFreeEnergy (belief t ht hp hr) π := by
  have := isProbabilityMeasure_prior t ht
  have h := (freeEnergy_decomposition _ (belief t ht hp hr)).2.2.2.2.1
  rw [matrixPosterior_belief, klDiv_self, ENNReal.toReal_zero, zero_add] at h
  exact h

/-- With two observations every clause applies: the evidence is positive, the divergence from
the exact posterior is finite, and the free energy bounds the surprisal. -/
example : 0 < (observedJoint (agent 2 le_rfl)).real Set.univ ∧
    klDiv (meanFieldMeasure (belief 2 le_rfl isDist_half isDist_half))
      ((observedJoint (agent 2 le_rfl) Set.univ)⁻¹ • observedJoint (agent 2 le_rfl)) ≠ ⊤ ∧
    -Real.log ((observedJoint (agent 2 le_rfl)).real Set.univ) ≤
      freeEnergy (belief 2 le_rfl isDist_half isDist_half) := by
  have h := freeEnergy_decomposition _ (belief 2 le_rfl isDist_half isDist_half)
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Without observations the uniform belief has free energy zero. -/
private theorem freeEnergy_unobserved :
    freeEnergy (belief 0 (Nat.zero_le 2) isDist_half isDist_half) = 0 := by
  have : IsEmpty (Fin (agent 0 (Nat.zero_le 2)).t) := inferInstanceAs (IsEmpty (Fin 0))
  rw [freeEnergy_belief]
  simp only [policyFreeEnergy, Finset.univ_eq_empty, Finset.sum_empty]
  simp [kl, belief, agent]
  ring

/-- Without observations the evidence is one. -/
private theorem evidence_unobserved :
    (observedJoint (agent 0 (Nat.zero_le 2))).real Set.univ = 1 := by
  have := isProbabilityMeasure_prior 0 (Nat.zero_le 2)
  have : IsEmpty (Fin (agent 0 (Nat.zero_le 2)).t) := inferInstanceAs (IsEmpty (Fin 0))
  have hJ : ∀ A z, jointDensity (agent 0 (Nat.zero_le 2)) A z = 1 / 8 := by
    intro A z
    simp only [jointDensity, Finset.univ_eq_empty, Finset.prod_empty]
    norm_num [agent]
  rw [measureReal_def, observedJoint, withDensity_apply _ .univ, Measure.restrict_univ]
  simp only [hJ, lintegral_const, reference]
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.count_univ]
  simp

/-- Without observations the uniform belief minimizes the free energy, hence also the
divergence from the exact posterior, over the whole mean-field family. -/
example (r : MeanField (agent 0 (Nat.zero_le 2))) :
    (klDiv (meanFieldMeasure (belief 0 (Nat.zero_le 2) isDist_half isDist_half))
      ((observedJoint (agent 0 (Nat.zero_le 2)) Set.univ)⁻¹ •
        observedJoint (agent 0 (Nat.zero_le 2)))).toReal ≤
    (klDiv (meanFieldMeasure r)
      ((observedJoint (agent 0 (Nat.zero_le 2)) Set.univ)⁻¹ •
        observedJoint (agent 0 (Nat.zero_le 2)))).toReal := by
  refine (freeEnergy_decomposition _ _).2.2.2.2.2.2.2.2.mp (fun r => ?_) r
  have h := (freeEnergy_decomposition _ r).2.2.2.2.2.2.2.1
  rw [evidence_unobserved, Real.log_one, neg_zero] at h
  rwa [freeEnergy_unobserved]

/-- Zero masses are allowed: a belief certain of policy `0` and state `0` at both times pays
`log 2` for each of the policy, the initial state and the transition, plus the expected
surprisal of the single observation. -/
example : freeEnergy (belief 1 one_le_two isDist_point isDist_point) =
    3 * Real.log 2 - ∫ A, Real.log (A 0 0) ∂likelihoodPrior (agent 1 one_le_two) := by
  let : Unique (Fin (agent 1 one_le_two).t) := inferInstanceAs (Unique (Fin 1))
  rw [freeEnergy_belief]
  simp only [policyFreeEnergy, matrixPosterior_belief, Fintype.sum_unique]
  simp [kl, belief, agent, Fin.sum_univ_two]
  ring

end DomainsTest.Biology.POMDPFreeEnergyFreeenergyDecomposition
