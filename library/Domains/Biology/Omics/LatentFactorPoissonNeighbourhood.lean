/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.LatentFactorPoissonNetwork
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Latent-factor Poisson neighbourhood regression as one statement

`latentFactorPoissonNeighbourhoodModel` collects, over the model of
`Domains.Biology.Omics.LatentFactorPoissonNetwork`, what the neighbourhood regression of Žitnik and
Zupan says and when its node laws come from a joint law: the entries of the weight matrix, the
Poisson node laws, the estimated edges, the loss of each node, the fitting problem, the joint law
under nonpositive weights with its conditionals and dependence edges, and the two-gene example with
a positive weight. The proof puts the theorems about that model and about the Poisson Markov
network (`Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork`) together.
-/

@[expose] public section

namespace Domains.Biology.Omics.LatentFactorPoissonNeighbourhood

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork
open Domains.Biology.Omics.LatentFactorPoissonNetwork
open scoped BigOperators

-- The logarithm of the mean of `nodeLaw`; `condMean θ (edgeWeights U W) s x` is its exponential.
noncomputable def logRate {p r : ℕ} (θ : Fin p → ℝ)
    (U : Matrix (Fin r) (Fin p) ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : Fin p) (x : Fin p → ℕ) : ℝ :=
  θ s + ∑ t ∈ Finset.univ.erase s, edgeWeights U W s t * (x t : ℝ)

/-- Being a solution of the fitting problem does not assert that any solution exists. -/
noncomputable def isFit {p r n : ℕ} (θ : Fin p → ℝ)
    (data : Fin n → Fin p → ℕ) (α lambda : ℝ)
    (U : Matrix (Fin r) (Fin p) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsMinOn (fun A : Matrix (Fin r) (Fin p) ℝ × Matrix (Fin r) (Fin r) ℝ =>
    objective θ α lambda data A.1 A.2) Set.univ (U, W)

def offDiagonalNonpositive {p r : ℕ} (U : Matrix (Fin r) (Fin p) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ s t, s ≠ t → edgeWeights U W s t ≤ 0

/-- The event fixing every coordinate except `s`. -/
def conditioningEvent {p : ℕ} (s : Fin p) (x : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {y | ∀ t, t ≠ s → y t = x t}

set_option linter.unusedVariables false in
/-- Latent-factor Poisson neighbourhood regression and the restriction under which its
nodewise laws come from a joint pairwise Markov network. The full weight matrix is a symmetric
positive semidefinite Gram matrix of rank at most `r`; regression sums and edges omit its diagonal.
The fitting criterion is an average over a nonempty sample, suitable in particular for i.i.d.
observations. Intercepts are fixed during minimization over `U` and `W`. No optimizer existence,
uniqueness, statistical recovery, or unrestricted joint law is asserted.

The source fixes `lambda` on the entrywise ℓ₁ term. Its notation for the squared term is
ambiguous; here it is the stated columnwise sum of squared Euclidean norms, with coefficient
`(1 - lambda) / 2`. Joint normalizability means summability of
strictly positive unnormalized masses. The resulting probability measure has the stated
conditionals at every conditioning configuration and has exactly the nonzero-weight dependence
edges. The two-gene positive-interaction example witnesses the unrestricted obstruction. The
hypotheses on `n`, `α` and `lambda` are those of the fitting problem; the proof does not use them.

Sources: M. Žitnik and B. Zupan, *Gene network inference by fusing data from diverse distributions*,
Bioinformatics 31(12) (2015), i230–i239, Sections 3.1–3.4,
https://doi.org/10.1093/bioinformatics/btv258; E. Yang, P. Ravikumar, G. I. Allen and Z. Liu,
*Graphical models via generalized linear models*, NeurIPS 25 (2012); J. Besag,
*Spatial interaction and the statistical analysis of lattice systems*, JRSS B 36 (1974), 192–236. -/
theorem latentFactorPoissonNeighbourhoodModel
    (p r n : ℕ) (θ : Fin p → ℝ) (data : Fin n → Fin p → ℕ)
    (α lambda : ℝ)
    (hn : 0 < n) (hα : 0 ≤ α) (hLambda : lambda ∈ Set.Icc 0 1)
    (U : Matrix (Fin r) (Fin p) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (∀ s t, edgeWeights U W s t =
      ∑ a, ∑ b, ∑ c, U a s * W b a * W b c * U c t) ∧
    (∀ s t, edgeWeights U W s t = edgeWeights U W t s) ∧
    (edgeWeights U W).PosSemidef ∧ (edgeWeights U W).rank ≤ r ∧
    (∀ (s : Fin p) (x : Fin p → ℕ),
      0 < Real.exp (logRate θ U W s x) ∧
      IsProbabilityMeasure (nodeLaw θ U W s x) ∧
      (∀ k : ℕ, 0 < (nodeLaw θ U W s x).real {k} ∧
        (nodeLaw θ U W s x).real {k} =
          Real.exp (logRate θ U W s x) ^ k *
            Real.exp (-Real.exp (logRate θ U W s x)) / (Nat.factorial k : ℝ)) ∧
      (∫ k : ℕ, (k : ℝ) ∂(nodeLaw θ U W s x)) = Real.exp (logRate θ U W s x)) ∧
    (∀ s t, (s, t) ∈ edgeSet U W ↔ s ≠ t ∧ edgeWeights U W s t ≠ 0) ∧
    (∀ s, nodeLoss θ U W s data =
      (∑ i, (Real.exp (logRate θ U W s (data i)) -
        (data i s : ℝ) * logRate θ U W s (data i) +
        Real.log (Nat.factorial (data i s) : ℝ))) / (n : ℝ)) ∧
    (isFit θ data α lambda U W ↔
      ∀ (U' : Matrix (Fin r) (Fin p) ℝ) (W' : Matrix (Fin r) (Fin r) ℝ),
        objective θ α lambda data U W ≤
          objective θ α lambda data U' W') ∧
    (Summable (weight θ (edgeWeights U W)) ↔ offDiagonalNonpositive U W) ∧
    (offDiagonalNonpositive U W →
      ∃ (P : Measure (Fin p → ℕ)) (hP : IsProbabilityMeasure P),
        letI := hP
        (∀ x, P.real {x} =
          weight θ (edgeWeights U W) x / ∑' y, weight θ (edgeWeights U W) y) ∧
        (∀ (s : Fin p) (x : Fin p → ℕ),
          0 < P.real (conditioningEvent s x) ∧
          ∀ k : ℕ,
            P.real (conditioningEvent s x ∩ {y | y s = k}) /
              P.real (conditioningEvent s x) = (nodeLaw θ U W s x).real {k}) ∧
        (∀ s t, s ≠ t → (CondIndepGivenRest P s t ↔ edgeWeights U W s t = 0))) ∧
    (let U₂ : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1
     let W₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
     edgeWeights U₂ W₂ 0 1 = 1 ∧
       (∀ k : ℕ, weight (fun _ => 0) (edgeWeights U₂ W₂) (fun _ => k) =
         Real.exp ((k : ℝ) ^ 2) / (Nat.factorial k : ℝ) ^ 2) ∧
       ¬ Filter.Tendsto (fun k : ℕ => weight (fun _ => 0) (edgeWeights U₂ W₂) (fun _ => k))
         Filter.atTop (nhds 0) ∧
       ¬ Summable (weight (fun _ => 0) (edgeWeights U₂ W₂))) := by
  have hsym := edgeWeights_symm U W
  have hiso : (edgeWeights U W).IsSymm := edgeWeights_isSymm U W
  refine ⟨?_, hsym, (edgeWeights_gram U W).2.2.1, (edgeWeights_gram U W).2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the entries of the weight matrix
    intro s t
    simp only [edgeWeights, Matrix.of_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  · -- the node laws
    intro s x
    obtain ⟨h1, h2, h3⟩ := nodeLaw_poisson θ U W s x
    refine ⟨Real.exp_pos _, h1, fun k => ⟨?_, h2 k⟩, h3⟩
    rw [h2 k]; positivity
  · -- the estimated edges
    intro s t
    rw [(edgeSet_symm U W).2.2.2.1 s t, markovGraph_adj hiso]
  · -- the loss of each node
    intro s
    have h (i : Fin n) : Real.log ((nodeLaw θ U W s (data i)).real {data i s}) =
        -(Real.exp (logRate θ U W s (data i)) - (data i s : ℝ) * logRate θ U W s (data i) +
          Real.log (Nat.factorial (data i s) : ℝ)) := by
      rw [(nodeLaw_poisson θ U W s (data i)).2.1 (data i s)]
      change Real.log (Real.exp (logRate θ U W s (data i)) ^ data i s *
        Real.exp (-Real.exp (logRate θ U W s (data i))) / (Nat.factorial (data i s) : ℝ)) = _
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]
      ring
    rw [nodeLoss, Finset.sum_congr rfl fun i _ => h i, Finset.sum_neg_distrib]
    ring
  · simp only [isFit, isMinOn_univ_iff, Prod.forall]
  · exact summable_weight_iff_of_isSymm θ hiso
  · -- the joint law
    intro hneg
    have hs : Summable (weight θ (edgeWeights U W)) :=
      (summable_weight_iff_of_isSymm θ hiso).2 hneg
    have hZ := tsum_weight_pos θ (edgeWeights U W) hs
    have hmass (x : Fin p → ℕ) : (joint θ (edgeWeights U W) hs).toMeasure.real {x} =
        weight θ (edgeWeights U W) x / ∑' y, weight θ (edgeWeights U W) y := by
      have h0 : 0 ≤ weight θ (edgeWeights U W) x / ∑' y, weight θ (edgeWeights U W) y :=
        div_nonneg (Real.exp_pos _).le hZ.le
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        joint_apply, ENNReal.toReal_ofReal h0]
    refine ⟨(joint θ (edgeWeights U W) hs).toMeasure, inferInstance, hmass, ?_, ?_⟩
    · intro s x
      have hpos : 0 < (joint θ (edgeWeights U W) hs).toMeasure.real (conditioningEvent s x) := by
        refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := {x}) (by rintro y rfl t _; rfl))
        rw [hmass]; exact div_pos (Real.exp_pos _) hZ
      refine ⟨hpos, fun k => ?_⟩
      have hE : MeasurableSet (conditioningEvent s x) := (Set.to_countable _).measurableSet
      have h := congrArg (fun μ : Measure ℕ => μ.real {k}) (cond_map_eval_joint θ hiso hs s x)
      rw [show nodeLaw θ U W s x = poissonMeasure (condMean θ (edgeWeights U W) s x) from rfl, ← h]
      change _ = (((joint θ (edgeWeights U W) hs).toMeasure[|conditioningEvent s x]).map
        (fun y => y s)).real {k}
      have hc (A : Set (Fin p → ℕ)) :
          ((joint θ (edgeWeights U W) hs).toMeasure[|conditioningEvent s x]).real A =
          ((joint θ (edgeWeights U W) hs).toMeasure.real (conditioningEvent s x))⁻¹ *
            (joint θ (edgeWeights U W) hs).toMeasure.real (conditioningEvent s x ∩ A) := by
        simp only [measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [map_measureReal_apply (measurable_pi_apply s) (measurableSet_singleton k), hc,
        div_eq_inv_mul]
      rfl
    · exact (latentPoisson_markovGraph θ U W hneg).1
  · -- the two-gene example
    intro U₂ W₂
    have h1 : edgeWeights U₂ W₂ 0 1 = 1 := by
      rw [edgeWeights_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp [U₂, W₂]
    obtain ⟨h2, h3, h4⟩ := (latentPoisson_positive_weights (Fin 2)).2 U₂ W₂ h1
    have hk (k : ℕ) : (fun _ => k : Fin 2 → ℕ) = ![k, k] := by funext i; fin_cases i <;> rfl
    have h0 : (fun _ => 0 : Fin 2 → ℝ) = 0 := rfl
    refine ⟨h1, fun k => ?_, ?_, ?_⟩
    · rw [h0, hk]; exact h2 k
    · simp_rw [h0, hk]; exact not_tendsto_nhds_of_tendsto_atTop h3 0
    · rw [h0]; exact h4

end Domains.Biology.Omics.LatentFactorPoissonNeighbourhood
