/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Variational.MeanField
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational free energy of a POMDP generative model

A discrete-state partially observed Markov decision process with Dirichlet likelihood columns
has a mixed latent space: a likelihood matrix, and a policy with a hidden path. The reference
measure is the matrix prior times counting measure, and the observed joint and every
mean-field posterior have real densities over it.

* `freeEnergy_decomposition`: the variational free energy is the mean log-density ratio, splits
  into a matrix, a policy and a policy-conditioned state part, and equals the divergence from
  the exact posterior minus the log evidence.

The split evaluates the finite evidence lower bound at almost every likelihood matrix by
computing one- and two-coordinate means under products of probability vectors. The link with
the exact posterior computes the log-likelihood ratio of two densities over the reference
measure, which is integrable because the mean-field family has finite logarithmic moments.

## References

* L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston, *Active inference on
  discrete state-spaces: a synthesis*, Journal of Mathematical Psychology 99 (2020), 102447,
  Sections 4.2–4.3.
-/

@[expose] public section

namespace WantedExt.Biology.POMDPFreeEnergyWanted

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Probability.FiniteDist (IsDist)
open scoped BigOperators ENNReal

/-- A likelihood matrix, written as a family of columns indexed by hidden states. -/
abbrev Likelihood (m n : ℕ) := Fin (m + 1) → Fin (n + 1) → ℝ

/-- Policy and hidden path over the positive horizon `T + 1`. -/
abbrev DiscreteLatent (m k T : ℕ) := Fin (k + 1) × (Fin (T + 1) → Fin (m + 1))

/-- Categorical initial, policy and transition laws, observed outcomes, and positive
Dirichlet parameters. Policy indices enumerate the given finite set of action sequences. -/
structure Model (m n k T : ℕ) where
  α : Likelihood m n
  initial : Fin (m + 1) → ℝ
  policy : Fin (k + 1) → ℝ
  transition : Fin T → Fin (k + 1) → Fin (m + 1) → Fin (m + 1) → ℝ
  t : ℕ
  ht : t ≤ T + 1
  observations : Fin t → Fin (n + 1)
  hα : ∀ s o, 0 < α s o
  hInitial : IsDist initial
  hPolicy : IsDist policy
  hTransition : ∀ τ π s, IsDist (transition τ π s)
  hInitialPos : ∀ s, 0 < initial s
  hPolicyPos : ∀ π, 0 < policy π
  hTransitionPos : ∀ τ π s s', 0 < transition τ π s s'

/-- Independent Dirichlet priors on the likelihood columns. -/
noncomputable def likelihoodPrior {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n) :=
  Measure.pi fun s => dirichletMeasure (M.α s)

/-- Reference measure: the continuous matrix prior times finite counting measure. -/
noncomputable def reference {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (likelihoodPrior M).prod Measure.count

/-- The observed joint density relative to the matrix prior and counting measure.
Index `0` is time one; transition `τ` connects `τ.castSucc` to `τ.succ`. -/
noncomputable def jointDensity {m n k T : ℕ} (M : Model m n k T)
    (A : Likelihood m n) (z : DiscreteLatent m k T) : ℝ :=
  M.policy z.1 * M.initial (z.2 0) *
    (∏ τ : Fin T, M.transition τ z.1 (z.2 τ.castSucc) (z.2 τ.succ)) *
    ∏ τ : Fin M.t, A (z.2 ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ)

/-- The unnormalized joint for the fixed observations. -/
noncomputable def observedJoint {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (reference M).withDensity fun z => ENNReal.ofReal (jointDensity M z.1 z.2)

/-- Mean-field factors. The matrix factor is a density relative to the Dirichlet prior.
Finite logarithmic moments restrict the family to finite free energy. -/
structure MeanField {m n k T : ℕ} (M : Model m n k T) where
  matrixDensity : Likelihood m n → ℝ
  policy : Fin (k + 1) → ℝ
  state : Fin (k + 1) → Fin (T + 1) → Fin (m + 1) → ℝ
  hMatrixMeasurable : Measurable matrixDensity
  hMatrixNonneg : ∀ A, 0 ≤ matrixDensity A
  hMatrixMass : ∫⁻ A, ENNReal.ofReal (matrixDensity A) ∂likelihoodPrior M = 1
  hPolicy : IsDist policy
  hState : ∀ π τ, IsDist (state π τ)
  hMatrixLog : Integrable (fun A => Real.log (matrixDensity A))
    ((likelihoodPrior M).withDensity fun A => ENNReal.ofReal (matrixDensity A))
  hLikelihoodLog : ∀ (τ : Fin M.t) s, Integrable (fun A => Real.log (A s (M.observations τ)))
    ((likelihoodPrior M).withDensity fun A => ENNReal.ofReal (matrixDensity A))

/-- The continuous approximate posterior `Q(A)`. -/
noncomputable def matrixPosterior {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) :
    Measure (Likelihood m n) :=
  (likelihoodPrior M).withDensity fun A => ENNReal.ofReal (q.matrixDensity A)

/-- `Q(π) ∏τ Q(sτ | π)` on the finite latent space. -/
noncomputable def discretePosterior {m n k T : ℕ} {M : Model m n k T} (q : MeanField M)
    (z : DiscreteLatent m k T) : ℝ :=
  q.policy z.1 * ∏ τ, q.state z.1 τ (z.2 τ)

/-- The mixed discrete–continuous mean-field posterior `Q(A) Q(π) ∏τ Q(sτ | π)`. -/
noncomputable def meanFieldMeasure {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (reference M).withDensity fun z =>
    ENNReal.ofReal (q.matrixDensity z.1 * discretePosterior q z.2)

/-- Variational free energy, using the existing finite ELBO for the discrete latent
variables and integrating the matrix contribution against its continuous posterior. -/
noncomputable def freeEnergy {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) : ℝ :=
  ∫ A, Real.log (q.matrixDensity A) -
    Cslib.MachineLearning.Variational.elbo (jointDensity M A) (discretePosterior q)
      ∂matrixPosterior q

/-- The four terms of policy-conditioned free energy: state negative entropy,
observed likelihood, initial-state prior, and consecutive-state transitions. -/
noncomputable def policyFreeEnergy {m n k T : ℕ} {M : Model m n k T} (q : MeanField M)
    (π : Fin (k + 1)) : ℝ :=
  (∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s)) -
  (∑ τ : Fin M.t, ∑ s, q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s *
    ∫ A, Real.log (A s (M.observations τ)) ∂matrixPosterior q) -
  (∑ s, q.state π 0 s * Real.log (M.initial s)) -
  ∑ τ : Fin T, ∑ s, ∑ s', q.state π τ.castSucc s * q.state π τ.succ s' *
    Real.log (M.transition τ π s s')

/-! ## Sums over hidden paths -/

section PathSums

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] {w : ι → S → ℝ}

/-- The entries of a product of vectors that each sum to one sum to one. -/
private theorem sum_pathWeight (hw : ∀ i, ∑ s, w i s = 1) :
    ∑ x : ι → S, ∏ i, w i (x i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hw]

/-- Summing a function of one coordinate against a product of vectors that each sum to one
leaves its sum against that coordinate's vector. -/
private theorem sum_pathWeight_mul (hw : ∀ i, ∑ s, w i s = 1) (i : ι) (f : S → ℝ) :
    ∑ x : ι → S, (∏ j, w j (x j)) * f (x i) = ∑ s, w i s * f s := by
  have h := Fintype.prod_sum fun j s => w j s * if j = i then f s else 1
  rw [Fintype.prod_eq_single i fun j hj => by simp [hj, hw]] at h
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  exact h.symm

/-- Summing a function of two distinct coordinates against a product of vectors that each sum
to one leaves its sum against the product of those two vectors. -/
private theorem sum_pathWeight_mul₂ (hw : ∀ i, ∑ s, w i s = 1) {i j : ι} (hij : i ≠ j)
    (f : S → S → ℝ) :
    ∑ x : ι → S, (∏ l, w l (x l)) * f (x i) (x j) =
      ∑ s, ∑ s', w i s * w j s' * f s s' := by
  classical
  have hs : ∀ s, ∑ x : ι → S, (∏ l, w l (x l)) * ((if x i = s then 1 else 0) * f s (x j)) =
      ∑ s', w i s * w j s' * f s s' := by
    intro s
    have h := Fintype.prod_sum fun l a =>
      w l a * ((if l = i then if a = s then 1 else 0 else 1) * if l = j then f s a else 1)
    rw [Fintype.prod_eq_mul i j hij fun l hl => by simp [hl.1, hl.2, hw]] at h
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      hij, hij.symm, ite_false, one_mul, mul_one] at h
    rw [← h]
    simp [Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_congr rfl fun s _ => hs s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  simp

end PathSums

/-! ## Densities over a common reference measure -/

/-- The log-likelihood ratio of two measures with real densities `f ≥ 0` and `g > 0` over a
common reference measure is `log f - log g`. -/
private theorem llr_withDensity_ofReal {X : Type*} [MeasurableSpace X] {R : Measure X}
    [SigmaFinite R] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ᵐ x ∂R, 0 < g x) :
    llr (R.withDensity fun x => ENNReal.ofReal (f x))
        (R.withDensity fun x => ENNReal.ofReal (g x))
      =ᵐ[R.withDensity fun x => ENNReal.ofReal (f x)]
        fun x => Real.log (f x) - Real.log (g x) := by
  have h1 := Measure.rnDeriv_withDensity_right (R.withDensity fun x => ENNReal.ofReal (f x)) R
    hg.ennreal_ofReal.aemeasurable (hg0.mono fun x hx => by simpa using hx)
    (ae_of_all _ fun x => ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity R hf.ennreal_ofReal
  rw [Filter.EventuallyEq, ae_withDensity_iff hf.ennreal_ofReal]
  filter_upwards [h1, h2, hg0] with x h1 h2 hx hfx
  have hfx' : 0 < f x := by simpa using hfx
  rw [llr, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (hf0 x), Real.log_mul (inv_ne_zero hx.ne') hfx'.ne', Real.log_inv]
  ring

/-! ## The generative model -/

section Generative

variable {m n k T : ℕ} (M : Model m n k T)

private theorem isProbabilityMeasure_likelihoodPrior :
    IsProbabilityMeasure (likelihoodPrior M) := by
  have := fun s => isProbabilityMeasure_dirichletMeasure (M.hα s)
  unfold likelihoodPrior
  infer_instance

/-- Almost every matrix drawn from the prior has entries in `(0, 1]`. -/
private theorem ae_likelihoodPrior :
    ∀ᵐ A ∂likelihoodPrior M, ∀ s o, 0 < A s o ∧ A s o ≤ 1 := by
  have := fun s => isProbabilityMeasure_dirichletMeasure (M.hα s)
  rw [ae_all_iff]
  intro s
  have h := (Measure.quasiMeasurePreserving_eval (fun s => dirichletMeasure (M.α s)) s).ae
    (ae_dirichletMeasure (M.α s))
  filter_upwards [h] with A hA o
  exact ⟨hA.1 o, hA.2 ▸ Finset.single_le_sum (f := A s) (fun i _ => (hA.1 i).le)
    (Finset.mem_univ o)⟩

private theorem isFiniteMeasure_reference : IsFiniteMeasure (reference M) := by
  have := isProbabilityMeasure_likelihoodPrior M
  unfold reference
  infer_instance

private theorem ae_reference :
    ∀ᵐ z ∂reference M, ∀ s o, 0 < z.1 s o ∧ z.1 s o ≤ 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_likelihoodPrior M)

private theorem measurable_jointDensity :
    Measurable fun z : Likelihood m n × DiscreteLatent m k T => jointDensity M z.1 z.2 := by
  refine measurable_from_prod_countable_left fun z => ?_
  simp only [jointDensity]
  fun_prop

/-- The part of the joint density that does not depend on the likelihood matrix. -/
private noncomputable def pathPrior (z : DiscreteLatent m k T) : ℝ :=
  M.policy z.1 * M.initial (z.2 0) *
    ∏ τ : Fin T, M.transition τ z.1 (z.2 τ.castSucc) (z.2 τ.succ)

private theorem pathPrior_pos (z : DiscreteLatent m k T) : 0 < pathPrior M z :=
  mul_pos (mul_pos (M.hPolicyPos _) (M.hInitialPos _))
    (Finset.prod_pos fun _ _ => M.hTransitionPos _ _ _ _)

private theorem jointDensity_pos {A : Likelihood m n} (hA : ∀ s o, 0 < A s o)
    (z : DiscreteLatent m k T) : 0 < jointDensity M A z :=
  mul_pos (pathPrior_pos M z) (Finset.prod_pos fun _ _ => hA _ _)

private theorem jointDensity_le {A : Likelihood m n} (hA : ∀ s o, 0 < A s o ∧ A s o ≤ 1)
    (z : DiscreteLatent m k T) : jointDensity M A z ≤ pathPrior M z :=
  mul_le_of_le_one_right (pathPrior_pos M z).le
    (Finset.prod_le_one₀ (fun _ _ => (hA _ _).1.le) fun _ _ => (hA _ _).2)

private theorem ae_jointDensity_pos : ∀ᵐ z ∂reference M, 0 < jointDensity M z.1 z.2 :=
  (ae_reference M).mono fun z hz => jointDensity_pos M (fun s o => (hz s o).1) z.2

private theorem isFiniteMeasure_observedJoint : IsFiniteMeasure (observedJoint M) := by
  have := isFiniteMeasure_reference M
  refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral (Integrable.of_bound
    (measurable_jointDensity M).aestronglyMeasurable (∑ z, pathPrior M z) ?_))
  filter_upwards [ae_reference M, ae_jointDensity_pos M] with z hz hpos
  rw [Real.norm_of_nonneg hpos.le]
  exact (jointDensity_le M hz z.2).trans
    (Finset.single_le_sum (fun z _ => (pathPrior_pos M z).le) (Finset.mem_univ z.2))

private theorem reference_absolutelyContinuous_observedJoint :
    reference M ≪ observedJoint M :=
  withDensity_absolutelyContinuous' (measurable_jointDensity M).ennreal_ofReal.aemeasurable
    ((ae_jointDensity_pos M).mono fun z hz => by simpa using hz)

private theorem observedJoint_univ_ne_zero : observedJoint M Set.univ ≠ 0 := by
  intro h
  have := isProbabilityMeasure_likelihoodPrior M
  have h' := reference_absolutelyContinuous_observedJoint M h
  rw [reference, Measure.prod_apply .univ] at h'
  simp at h'

private theorem isProbabilityMeasure_posterior :
    IsProbabilityMeasure ((observedJoint M Set.univ)⁻¹ • observedJoint M) := by
  have := isFiniteMeasure_observedJoint M
  exact ⟨by simp [ENNReal.inv_mul_cancel (observedJoint_univ_ne_zero M) (measure_ne_top _ _)]⟩

/-- The logarithm of the joint density at a matrix with positive entries. -/
private theorem log_jointDensity {A : Likelihood m n} (hA : ∀ s o, 0 < A s o)
    (z : DiscreteLatent m k T) :
    Real.log (jointDensity M A z) = Real.log (M.policy z.1) + Real.log (M.initial (z.2 0)) +
      ∑ τ : Fin T, Real.log (M.transition τ z.1 (z.2 τ.castSucc) (z.2 τ.succ)) +
      ∑ τ : Fin M.t,
        Real.log (A (z.2 ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ)) := by
  have h1 := (M.hPolicyPos z.1).ne'
  have h2 := (M.hInitialPos (z.2 0)).ne'
  have h3 : ∏ τ : Fin T, M.transition τ z.1 (z.2 τ.castSucc) (z.2 τ.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun τ _ => (M.hTransitionPos _ _ _ _).ne'
  have h4 : ∏ τ : Fin M.t,
      A (z.2 ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun τ _ => (hA _ _).ne'
  rw [jointDensity, Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
    Real.log_prod fun τ _ => (M.hTransitionPos _ _ _ _).ne',
    Real.log_prod fun τ _ => (hA _ _).ne']

end Generative

/-! ## The mean-field posterior -/

section Posterior

variable {m n k T : ℕ} {M : Model m n k T} (q : MeanField M)

private theorem isProbabilityMeasure_matrixPosterior :
    IsProbabilityMeasure (matrixPosterior q) :=
  ⟨by rw [matrixPosterior, withDensity_apply _ .univ, Measure.restrict_univ, q.hMatrixMass]⟩

private theorem ae_matrixPosterior : ∀ᵐ A ∂matrixPosterior q, ∀ s o, 0 < A s o :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_likelihoodPrior M).mono fun _ hA s o => (hA s o).1)

private theorem ae_matrixDensity_pos : ∀ᵐ A ∂matrixPosterior q, 0 < q.matrixDensity A := by
  rw [matrixPosterior, ae_withDensity_iff q.hMatrixMeasurable.ennreal_ofReal]
  exact ae_of_all _ fun A hA => by simpa using hA

private theorem discretePosterior_nonneg (z : DiscreteLatent m k T) :
    0 ≤ discretePosterior q z :=
  mul_nonneg (q.hPolicy.1 _) (Finset.prod_nonneg fun _ _ => (q.hState _ _).1 _)

private theorem sum_discretePosterior : ∑ z, discretePosterior q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [discretePosterior, ← Finset.mul_sum,
    sum_pathWeight fun τ => (q.hState _ τ).2, mul_one]
  exact q.hPolicy.2

/-- The law of the policy and hidden path under the mean-field posterior. -/
private noncomputable def discreteLaw : Measure (DiscreteLatent m k T) :=
  Measure.count.withDensity fun z => ENNReal.ofReal (discretePosterior q z)

private theorem discreteLaw_singleton (z : DiscreteLatent m k T) :
    discreteLaw q {z} = ENNReal.ofReal (discretePosterior q z) := by
  rw [discreteLaw, withDensity_apply _ (measurableSet_singleton z), lintegral_singleton,
    Measure.count_singleton, mul_one]

private theorem isProbabilityMeasure_discreteLaw : IsProbabilityMeasure (discreteLaw q) := by
  constructor
  rw [discreteLaw, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun z _ => discretePosterior_nonneg q z,
    sum_discretePosterior, ENNReal.ofReal_one]

private theorem integral_discreteLaw (f : DiscreteLatent m k T → ℝ) :
    ∫ z, f z ∂discreteLaw q = ∑ z, discretePosterior q z * f z := by
  have := isProbabilityMeasure_discreteLaw q
  rw [integral_fintype .of_finite]
  simp only [measureReal_def, discreteLaw_singleton,
    ENNReal.toReal_ofReal (discretePosterior_nonneg q _), smul_eq_mul]

private theorem ae_discretePosterior_pos : ∀ᵐ z ∂discreteLaw q, 0 < discretePosterior q z := by
  rw [discreteLaw, ae_withDensity_iff .of_discrete]
  exact ae_of_all _ fun z hz => by simpa using hz

/-- The mean-field posterior is the product of its matrix and discrete factors. -/
private theorem meanFieldMeasure_eq_prod :
    meanFieldMeasure q = (matrixPosterior q).prod (discreteLaw q) := by
  have := isProbabilityMeasure_likelihoodPrior M
  rw [matrixPosterior, discreteLaw,
    prod_withDensity q.hMatrixMeasurable.ennreal_ofReal .of_discrete, meanFieldMeasure, reference]
  simp only [ENNReal.ofReal_mul (q.hMatrixNonneg _)]

private theorem isProbabilityMeasure_meanFieldMeasure :
    IsProbabilityMeasure (meanFieldMeasure q) := by
  have := isProbabilityMeasure_matrixPosterior q
  have := isProbabilityMeasure_discreteLaw q
  rw [meanFieldMeasure_eq_prod]
  infer_instance

/-! ### Integrability of the log-density ratio -/

private theorem integrable_log_matrixDensity :
    Integrable (fun A => Real.log (q.matrixDensity A)) (matrixPosterior q) :=
  q.hMatrixLog

private theorem integrable_log_likelihood (τ : Fin M.t) (s : Fin (m + 1)) :
    Integrable (fun A => Real.log (A s (M.observations τ))) (matrixPosterior q) :=
  q.hLikelihoodLog τ s

private theorem integrable_log_jointDensity (z : DiscreteLatent m k T) :
    Integrable (fun A => Real.log (jointDensity M A z)) (matrixPosterior q) := by
  have := isProbabilityMeasure_matrixPosterior q
  refine Integrable.congr ((integrable_const _).add
    (integrable_finsetSum _ fun τ _ => integrable_log_likelihood q τ _))
    ((ae_matrixPosterior q).mono fun A hA => (log_jointDensity M hA z).symm)

private theorem measurable_logRatio :
    Measurable fun z : Likelihood m n × DiscreteLatent m k T =>
      Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
        Real.log (jointDensity M z.1 z.2) := by
  have h : Measurable (discretePosterior q) := .of_discrete
  exact ((q.hMatrixMeasurable.comp measurable_fst).mul (h.comp measurable_snd)).log.sub
    (measurable_jointDensity M).log

/-- Almost surely the log-density of the mean-field posterior is the sum of its factors'. -/
private theorem ae_log_split : (fun z : Likelihood m n × DiscreteLatent m k T =>
      Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
        Real.log (jointDensity M z.1 z.2)) =ᵐ[(matrixPosterior q).prod (discreteLaw q)]
    fun z => Real.log (q.matrixDensity z.1) + Real.log (discretePosterior q z.2) -
      Real.log (jointDensity M z.1 z.2) := by
  have := isProbabilityMeasure_matrixPosterior q
  have := isProbabilityMeasure_discreteLaw q
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_matrixDensity_pos q),
    Measure.quasiMeasurePreserving_snd.ae (ae_discretePosterior_pos q)] with z h1 h2
  rw [Real.log_mul h1.ne' h2.ne']

private theorem integrable_logRatio :
    Integrable (fun z => Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
      Real.log (jointDensity M z.1 z.2)) (meanFieldMeasure q) := by
  have := isProbabilityMeasure_matrixPosterior q
  have := isProbabilityMeasure_discreteLaw q
  rw [meanFieldMeasure_eq_prod, integrable_congr (ae_log_split q),
    integrable_prod_iff' ((measurable_logRatio q).aestronglyMeasurable.congr (ae_log_split q))]
  have h : ∀ z, Integrable (fun A => Real.log (q.matrixDensity A) +
      Real.log (discretePosterior q z) - Real.log (jointDensity M A z)) (matrixPosterior q) :=
    fun z => ((integrable_log_matrixDensity q).add
      (integrable_const (Real.log (discretePosterior q z)))).sub (integrable_log_jointDensity q z)
  exact ⟨ae_of_all _ h, .of_finite⟩

/-! ### The free energy as a log-density ratio -/

private theorem freeEnergy_eq_integral :
    freeEnergy q = ∫ z, Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
      Real.log (jointDensity M z.1 z.2) ∂meanFieldMeasure q := by
  have := isProbabilityMeasure_matrixPosterior q
  have := isProbabilityMeasure_discreteLaw q
  have hint := integrable_logRatio q
  rw [meanFieldMeasure_eq_prod, integrable_congr (ae_log_split q)] at hint
  rw [meanFieldMeasure_eq_prod, integral_congr_ae (ae_log_split q), integral_prod _ hint,
    freeEnergy]
  refine integral_congr_ae (ae_of_all _ fun A => ?_)
  simp only [integral_discreteLaw, Cslib.MachineLearning.Variational.elbo]
  calc Real.log (q.matrixDensity A) - ∑ z, discretePosterior q z *
        (Real.log (jointDensity M A z) - Real.log (discretePosterior q z))
      = (∑ z, discretePosterior q z) * Real.log (q.matrixDensity A) - ∑ z,
        discretePosterior q z *
          (Real.log (jointDensity M A z) - Real.log (discretePosterior q z)) := by
        rw [sum_discretePosterior, one_mul]
    _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring

/-! ### Divergence from the exact posterior -/

private theorem meanFieldMeasure_absolutelyContinuous :
    meanFieldMeasure q ≪ observedJoint M :=
  (withDensity_absolutelyContinuous _ _).trans (reference_absolutelyContinuous_observedJoint M)

private theorem meanFieldMeasure_absolutelyContinuous_posterior :
    meanFieldMeasure q ≪ (observedJoint M Set.univ)⁻¹ • observedJoint M := by
  have := isFiniteMeasure_observedJoint M
  exact (meanFieldMeasure_absolutelyContinuous q).trans
    (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))

private theorem llr_posterior :
    llr (meanFieldMeasure q) ((observedJoint M Set.univ)⁻¹ • observedJoint M)
      =ᵐ[meanFieldMeasure q] fun z =>
        Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
          Real.log (jointDensity M z.1 z.2) + Real.log ((observedJoint M).real Set.univ) := by
  have := isFiniteMeasure_reference M
  have := isFiniteMeasure_observedJoint M
  have := isProbabilityMeasure_meanFieldMeasure q
  have h : Measurable (discretePosterior q) := .of_discrete
  have h1 : llr (meanFieldMeasure q) (observedJoint M) =ᵐ[meanFieldMeasure q] fun z =>
      Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
        Real.log (jointDensity M z.1 z.2) :=
    llr_withDensity_ofReal
      ((q.hMatrixMeasurable.comp measurable_fst).mul (h.comp measurable_snd))
      (measurable_jointDensity M)
      (fun z => mul_nonneg (q.hMatrixNonneg _) (discretePosterior_nonneg q _))
      (ae_jointDensity_pos M)
  filter_upwards [h1, llr_smul_right (meanFieldMeasure_absolutelyContinuous q)
    (observedJoint M Set.univ)⁻¹ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (observedJoint_univ_ne_zero M))] with z h1 h2
  rw [h2, h1, ENNReal.toReal_inv, Real.log_inv, measureReal_def]
  ring

private theorem klDiv_posterior_ne_top :
    klDiv (meanFieldMeasure q) ((observedJoint M Set.univ)⁻¹ • observedJoint M) ≠ ∞ := by
  have := isProbabilityMeasure_meanFieldMeasure q
  exact klDiv_ne_top (meanFieldMeasure_absolutelyContinuous_posterior q)
    (((integrable_logRatio q).add (integrable_const _)).congr (llr_posterior q).symm)

private theorem toReal_klDiv_posterior :
    (klDiv (meanFieldMeasure q) ((observedJoint M Set.univ)⁻¹ • observedJoint M)).toReal =
      freeEnergy q + Real.log ((observedJoint M).real Set.univ) := by
  have := isProbabilityMeasure_meanFieldMeasure q
  have := isProbabilityMeasure_posterior M
  rw [toReal_klDiv_of_measure_eq (meanFieldMeasure_absolutelyContinuous_posterior q)
      (by rw [measure_univ, measure_univ]),
    integral_congr_ae (llr_posterior q),
    integral_add (integrable_logRatio q) (integrable_const _), ← freeEnergy_eq_integral]
  simp

/-! ### Splitting into matrix, policy and state terms -/

private theorem toReal_klDiv_matrixPosterior :
    (klDiv (matrixPosterior q) (likelihoodPrior M)).toReal =
      ∫ A, Real.log (q.matrixDensity A) ∂matrixPosterior q := by
  have := isProbabilityMeasure_matrixPosterior q
  have := isProbabilityMeasure_likelihoodPrior M
  have hac : matrixPosterior q ≪ likelihoodPrior M := withDensity_absolutelyContinuous _ _
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  refine integral_congr_ae ?_
  filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity (likelihoodPrior M)
    q.hMatrixMeasurable.ennreal_ofReal)] with A hA
  rw [llr, matrixPosterior, hA, ENNReal.toReal_ofReal (q.hMatrixNonneg A)]

/-- The policy-conditioned free energy at a fixed likelihood matrix. -/
private noncomputable def matrixFreeEnergy (A : Likelihood m n) (π : Fin (k + 1)) : ℝ :=
  (∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s)) -
  (∑ τ : Fin M.t, ∑ s, q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s *
    Real.log (A s (M.observations τ))) -
  (∑ s, q.state π 0 s * Real.log (M.initial s)) -
  ∑ τ : Fin T, ∑ s, ∑ s', q.state π τ.castSucc s * q.state π τ.succ s' *
    Real.log (M.transition τ π s s')

private theorem integrable_matrixFreeEnergy (π : Fin (k + 1)) :
    Integrable (fun A => matrixFreeEnergy q A π) (matrixPosterior q) := by
  have := isProbabilityMeasure_matrixPosterior q
  exact (((integrable_const _).sub (integrable_finsetSum _ fun τ _ => integrable_finsetSum _
    fun s _ => (integrable_log_likelihood q τ s).const_mul _)).sub (integrable_const _)).sub
      (integrable_const _)

private theorem integral_matrixFreeEnergy (π : Fin (k + 1)) :
    ∫ A, matrixFreeEnergy q A π ∂matrixPosterior q = policyFreeEnergy q π := by
  have := isProbabilityMeasure_matrixPosterior q
  have h : ∀ τ : Fin M.t, ∀ s ∈ Finset.univ, Integrable (fun A : Likelihood m n =>
      q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s * Real.log (A s (M.observations τ)))
      (matrixPosterior q) := fun τ s _ => (integrable_log_likelihood q τ s).const_mul _
  have h' := integrable_finsetSum Finset.univ fun τ _ => integrable_finsetSum _ (h τ)
  simp only [matrixFreeEnergy, policyFreeEnergy]
  have h₁ : Integrable (fun A : Likelihood m n =>
      (∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s)) - ∑ τ : Fin M.t, ∑ s,
        q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s * Real.log (A s (M.observations τ)))
      (matrixPosterior q) := (integrable_const _).sub h'
  have h₂ : Integrable (fun A : Likelihood m n =>
      (∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s)) - (∑ τ : Fin M.t, ∑ s,
        q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s * Real.log (A s (M.observations τ))) -
      ∑ s, q.state π 0 s * Real.log (M.initial s))
      (matrixPosterior q) := h₁.sub (integrable_const _)
  rw [integral_sub h₂ (integrable_const _), integral_sub h₁ (integrable_const _),
    integral_sub (integrable_const _) h',
    integral_finsetSum _ fun τ _ => integrable_finsetSum _ (h τ)]
  simp only [integral_finsetSum _ (h _), integral_const_mul, integral_const, probReal_univ,
    one_smul]

/-- The finite evidence lower bound at a matrix with positive entries, by policy. -/
private theorem elbo_jointDensity {A : Likelihood m n} (hA : ∀ s o, 0 < A s o) :
    Cslib.MachineLearning.Variational.elbo (jointDensity M A) (discretePosterior q) =
      -Cslib.MachineLearning.Variational.kl q.policy M.policy -
        ∑ π, q.policy π * matrixFreeEnergy q A π := by
  have hterm : ∀ (π : Fin (k + 1)) (x : Fin (T + 1) → Fin (m + 1)),
      discretePosterior q (π, x) *
        (Real.log (jointDensity M A (π, x)) - Real.log (discretePosterior q (π, x))) =
      q.policy π * ((∏ τ, q.state π τ (x τ)) *
          (Real.log (M.policy π) - Real.log (q.policy π)) +
        (∏ τ, q.state π τ (x τ)) * Real.log (M.initial (x 0)) +
        ∑ τ : Fin T, (∏ τ, q.state π τ (x τ)) *
          Real.log (M.transition τ π (x τ.castSucc) (x τ.succ)) +
        ∑ τ : Fin M.t, (∏ τ, q.state π τ (x τ)) *
          Real.log (A (x ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ)) -
        ∑ τ, (∏ τ, q.state π τ (x τ)) * Real.log (q.state π τ (x τ))) := by
    intro π x
    rw [log_jointDensity M hA]
    simp only [discretePosterior, ← Finset.mul_sum]
    by_cases h1 : q.policy π = 0
    · simp [h1]
    by_cases h2 : ∏ τ, q.state π τ (x τ) = 0
    · simp [h2]
    rw [Real.log_mul h1 h2, Real.log_prod fun τ hτ => Finset.prod_ne_zero_iff.mp h2 τ hτ]
    ring
  have hπ : ∀ π, ∑ x : Fin (T + 1) → Fin (m + 1), discretePosterior q (π, x) *
        (Real.log (jointDensity M A (π, x)) - Real.log (discretePosterior q (π, x))) =
      -(q.policy π * (Real.log (q.policy π) - Real.log (M.policy π))) -
        q.policy π * matrixFreeEnergy q A π := by
    intro π
    have hw := fun τ => (q.hState π τ).2
    rw [Finset.sum_congr rfl fun x _ => hterm π x, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ x : Fin (T + 1) → Fin (m + 1), ∑ τ : Fin T, (∏ τ, q.state π τ (x τ)) *
        Real.log (M.transition τ π (x τ.castSucc) (x τ.succ)) =
        ∑ τ : Fin T, ∑ s, ∑ s', q.state π τ.castSucc s * q.state π τ.succ s' *
          Real.log (M.transition τ π s s') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => sum_pathWeight_mul₂ hw
        (Fin.castSucc_lt_succ (i := τ)).ne fun s s' => Real.log (M.transition τ π s s')
    have e2 : ∑ x : Fin (T + 1) → Fin (m + 1), ∑ τ : Fin M.t, (∏ τ, q.state π τ (x τ)) *
        Real.log (A (x ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ)) =
        ∑ τ : Fin M.t, ∑ s, q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s *
          Real.log (A s (M.observations τ)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => sum_pathWeight_mul hw
        ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ fun s => Real.log (A s (M.observations τ))
    have e3 : ∑ x : Fin (T + 1) → Fin (m + 1), ∑ i, (∏ τ, q.state π τ (x τ)) *
        Real.log (q.state π i (x i)) =
        ∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => sum_pathWeight_mul hw τ fun s =>
        Real.log (q.state π τ s)
    have e4 := sum_pathWeight_mul hw 0 fun s => Real.log (M.initial s)
    rw [e1, e2, e3, e4, ← Finset.sum_mul, sum_pathWeight hw, matrixFreeEnergy]
    ring
  rw [Cslib.MachineLearning.Variational.elbo, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun π _ => hπ π, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Cslib.MachineLearning.Variational.kl]

private theorem freeEnergy_eq_split :
    freeEnergy q = (klDiv (matrixPosterior q) (likelihoodPrior M)).toReal +
      Cslib.MachineLearning.Variational.kl q.policy M.policy +
      ∑ π, q.policy π * policyFreeEnergy q π := by
  have := isProbabilityMeasure_matrixPosterior q
  have hint : ∀ π ∈ Finset.univ, Integrable (fun A => q.policy π * matrixFreeEnergy q A π)
      (matrixPosterior q) := fun π _ => (integrable_matrixFreeEnergy q π).const_mul _
  have hkl : Integrable (fun A => Real.log (q.matrixDensity A) +
      Cslib.MachineLearning.Variational.kl q.policy M.policy) (matrixPosterior q) :=
    (integrable_log_matrixDensity q).add (integrable_const _)
  calc freeEnergy q = ∫ A, Real.log (q.matrixDensity A) +
        Cslib.MachineLearning.Variational.kl q.policy M.policy +
          ∑ π, q.policy π * matrixFreeEnergy q A π ∂matrixPosterior q := by
        refine integral_congr_ae ((ae_matrixPosterior q).mono fun A hA => ?_)
        simp only [elbo_jointDensity q hA]
        ring
    _ = _ := by
        rw [integral_add hkl (integrable_finsetSum _ hint),
          integral_add (integrable_log_matrixDensity q) (integrable_const _),
          integral_finsetSum _ hint, toReal_klDiv_matrixPosterior]
        simp only [integral_const_mul, integral_matrixFreeEnergy, integral_const, probReal_univ,
          one_smul]

end Posterior

/-- **Variational free energy of a POMDP generative model.** For finite nonempty hidden-state,
outcome and policy sets, a positive horizon, categorical initial/policy/transition laws,
Dirichlet likelihood-column priors and a mean-field posterior, the expected log-density ratio
is the sum of the matrix KL, policy KL and expected policy-conditioned free energy.
It also equals KL to the exact posterior minus log evidence and upper-bounds surprisal.
Minimizing over the stated mean-field family is therefore equivalent to minimizing KL to
that posterior; this asserts neither existence of a minimizer nor convergence of an algorithm.

The matrix prior is used as the reference measure, so its density is one and its log cancels
in the ratio. The finite KL formula is the one identified with measure-theoretic divergence by
`InformationTheory.toReal_klDiv_eq_sum`. The four policy terms are `policyFreeEnergy`.
Positive initial, policy and transition probabilities and finite logarithmic moments are
explicit support/finiteness conditions for the real-valued identities. Zero posterior masses
are allowed. A positive horizon is written `T + 1`, with `T` transitions and `t ≤ T + 1`
observations; arbitrary finite nonempty alphabets are represented by `Fin (m + 1)`,
`Fin (n + 1)` and `Fin (k + 1)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Sections 4.2–4.3, Equations (5)–(6),
https://doi.org/10.1016/j.jmp.2020.102447. -/
theorem freeEnergy_decomposition {m n k T : ℕ} (M : Model m n k T) (q : MeanField M) :
  let J := observedJoint M
  let evidence := J.real Set.univ
  let posterior := (J Set.univ)⁻¹ • J
  let Q := meanFieldMeasure q
  let divergence := fun r : MeanField M => (klDiv (meanFieldMeasure r) posterior).toReal
  0 < evidence ∧ IsProbabilityMeasure posterior ∧ IsProbabilityMeasure Q ∧
  freeEnergy q =
    (∫ z, Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
      Real.log (jointDensity M z.1 z.2) ∂Q) ∧
  freeEnergy q = (klDiv (matrixPosterior q) (likelihoodPrior M)).toReal +
    Cslib.MachineLearning.Variational.kl q.policy M.policy +
    ∑ π, q.policy π * policyFreeEnergy q π ∧
  klDiv Q posterior ≠ ∞ ∧
  freeEnergy q = divergence q - Real.log evidence ∧
  -Real.log evidence ≤ freeEnergy q ∧
  ((∀ r : MeanField M, freeEnergy q ≤ freeEnergy r) ↔
    ∀ r : MeanField M, divergence q ≤ divergence r) := by
  have hfin := isFiniteMeasure_observedJoint M
  have hpost := isProbabilityMeasure_posterior M
  have hdiv : ∀ r : MeanField M, freeEnergy r =
      (klDiv (meanFieldMeasure r) ((observedJoint M Set.univ)⁻¹ • observedJoint M)).toReal -
        Real.log ((observedJoint M).real Set.univ) := fun r => by
    rw [toReal_klDiv_posterior]
    ring
  refine ⟨ENNReal.toReal_pos (observedJoint_univ_ne_zero M) (measure_ne_top _ _), hpost,
    isProbabilityMeasure_meanFieldMeasure q, freeEnergy_eq_integral q, freeEnergy_eq_split q,
    klDiv_posterior_ne_top q, hdiv q, ?_, ?_⟩
  · rw [hdiv q]
    linarith [ENNReal.toReal_nonneg (a := klDiv (meanFieldMeasure q)
      ((observedJoint M Set.univ)⁻¹ • observedJoint M))]
  · simp only [hdiv, sub_le_sub_iff_right]

end WantedExt.Biology.POMDPFreeEnergyWanted
