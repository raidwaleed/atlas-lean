/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Private empirical risk minimization and stochastic convex optimization

The performance measures and well-posedness of the private convex optimization setup:
attained empirical and population minima, integrability and continuity of the risks,
unique Euclidean projection, and the replacement sensitivity of gradient sums.

Sources: R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk
Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014), arXiv:1405.7085;
R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex Optimization
with Optimal Rates", NeurIPS (2019), arXiv:1908.09970.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.Crypto.Privacy CSLibExt.MachineLearning.GeneralizationBounds
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace CSLibExt.MachineLearning.PrivateConvexOptimization

/-- Expected excess empirical risk for a fixed sample `S`:
`E_{w∼A(S)}[F̂_S(w)] − inf_{v∈W} F̂_S(v)`, where `F̂_S` is the average loss over the `n` examples
of `S` and the expectation is over the mechanism's randomness.
Source: Bassily, Smith and Thakurta, FOCS (2014), arXiv:1405.7085. -/
noncomputable def excessEmpiricalRisk {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] {W : Set (EuclideanSpace ℝ (Fin d))}
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] (S : Fin n → Z) : ℝ :=
  (∫ w, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
    ⨅ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))

/-- Expected excess population risk: `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − inf_{v∈W} F(v)`, where
`F(v) = E_{z∼ν}[ℓ(v, z)]`, averaging over independent training examples and the mechanism's
randomness. Source: Bassily, Feldman, Talwar and Thakurta, NeurIPS (2019),
arXiv:1908.09970. -/
noncomputable def excessPopulationRisk {d n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {W : Set (EuclideanSpace ℝ (Fin d))} (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (ν : Measure Z) [IsProbabilityMeasure ν] (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] : ℝ :=
  (∫ S, (∫ w, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
    ∂Measure.pi (fun _ : Fin n ↦ ν)) -
    ⨅ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d))

/-- A real function continuous on a compact set `K` of Euclidean space is integrable, as a
function on the subtype `K`, against every finite measure on `K`. -/
private lemma integrable_subtype_of_continuousOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    (μ : Measure K) [IsFiniteMeasure μ] : Integrable (fun w : K ↦ f w) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact hf.domRestrict.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Private ERM and DP-SCO setup.** Let `W` be a nonempty closed convex set in `d`-dimensional
Euclidean space with `dist u v ≤ D` for all `u, v ∈ W`, and let every loss `w ↦ loss w z` be
`L`-Lipschitz on `W`. For a dataset `S` of `n ≥ 1` points, the empirical risk is the
mean `F̂_S(w) = (1/n) ∑ᵢ loss w (S i)`; for a probability measure `ν` on the data points, the
population risk is `F(w) = ∫ loss w z dν(z)`. Population finiteness is expressed by integrability
at one feasible point and measurable losses at every feasible point; Lipschitzness propagates
integrability. Then `W` is compact, both risks are continuous on `W`, the empirical and population
minima over `W` are attained, and every point of the space has a unique nearest point in `W`
(Euclidean projection is unique).

The results here require neither convexity of the losses nor differential privacy of
the mechanism. A private optimization mechanism is a Markov kernel `A` from datasets to `W` that is
`(ε, δ)`-differentially private, with `ε ≥ 0` and `δ ∈ [0, ∞]`: for every two datasets `S, S'`
that are equal or differ in one entry (replacement neighbours) and every measurable set `O` of
outputs, `P(A(S) ∈ O) ≤ exp ε · P(A(S') ∈ O) + δ`. Its expected excess empirical risk on a fixed
dataset `S` is `E_{w∼A(S)}[F̂_S(w)] − min_{v∈W} F̂_S(v)`, and its expected excess population risk
is `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − min_{v∈W} F(v)`, using both sources of randomness. The
randomized expectations of both risks are integrable, and each minimum is the value of the risk
at an attained minimizer.

For derivative-based algorithms, a fixed rule `g w z`, independent of the remaining dataset,
must give gradients or subgradients with norm at most `L` at every feasible `w`. The norm bound
is explicit also in the gradient case: Lipschitzness on a constrained set alone does not bound an
ambient gradient. At every feasible `w`, the sums `∑ᵢ g w (S i)` over two replacement neighbours
differ in norm by at most `2 * L`. This is a sensitivity bound at one fixed parameter, not by
itself a privacy guarantee for an optimizer.

Compactness, continuity, attained minima, the unique projection, the integrability claims and the
`2 * L` bound are derived here; the Markov-kernel encoding, equal datasets counting as
neighbours, and the explicit gradient-norm bound are this formalization's conventions.

Sources: R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk
Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014) (not read; unverified);
arXiv:1405.7085v2, Section 1, the problem formulation paragraph (a closed convex set and convex
`L`-Lipschitz losses; there the empirical loss is the sum `∑ᵢ ℓ(θ; dᵢ)`, not the mean, so its
excess empirical risk is `n` times the one above), equation (1) (expected excess empirical risk
over the algorithm's coins) and the differential privacy paragraph (neighbours differ in one
entry); R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex
Optimization with Optimal Rates", NeurIPS (2019) (not read; unverified); arXiv:1908.09970v1,
Section 2, the notation paragraph (a convex compact parameter set), the definitions of the
empirical loss as the mean `(1/n) ∑ᵢ ℓ(w, zᵢ)` and of the population loss, the stochastic
convex optimization paragraph (expected excess population loss over `S ∼ Dⁿ` and the
algorithm's randomness) and the differential privacy paragraph (datasets differing in exactly one
data point). -/
public theorem private_erm_and_sco_setup {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] (W : Set (EuclideanSpace ℝ (Fin d))) (D L : ℝ≥0)
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hW : W.Nonempty) (hclosed : IsClosed W) (hconvex : Convex ℝ W)
    (hdiam : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ D)
    (hlip : ∀ z, LipschitzOnWith L (fun w ↦ loss w z) W)
    (hmeas : ∀ w ∈ W, Measurable (loss w))
    (hfinite : ∃ w ∈ W, Integrable (loss w) ν)
    (A : Kernel (Fin n → Z) W) [IsMarkovKernel A] :
    IsCompact W ∧
    (∀ w ∈ W, Integrable (loss w) ν) ∧
    (∀ S : Fin n → Z, ContinuousOn (empiricalRisk loss S) W) ∧
    ContinuousOn (risk loss ν) W ∧
    (∃ empiricalMin : (Fin n → Z) → W, ∃ populationMin : W,
      (∀ S, IsMinOn (empiricalRisk loss S) W
        (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      IsMinOn (risk loss ν) W (populationMin : EuclideanSpace ℝ (Fin d)) ∧
      (∀ S, Integrable (fun w : W ↦
        empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      (∀ S, Integrable (fun w : W ↦
        risk loss ν (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      Integrable (fun S ↦ ∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
        (Measure.pi (fun _ : Fin n ↦ ν)) ∧
      (∀ S, excessEmpiricalRisk loss A S =
        (∫ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
          empiricalRisk loss S (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      excessPopulationRisk loss ν A =
        (∫ S, (∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
          ∂Measure.pi (fun _ : Fin n ↦ ν)) -
          risk loss ν (populationMin : EuclideanSpace ℝ (Fin d))) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ∃! p : W,
      ∀ v : W, dist u (p : EuclideanSpace ℝ (Fin d)) ≤
        dist u (v : EuclideanSpace ℝ (Fin d))) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d),
      (∀ w ∈ W, ∀ z, ‖g w z‖ ≤ L) →
      ((∀ w ∈ W, ∀ z, HasGradientAt (fun v ↦ loss v z) (g w z) w) ∨
        (∀ w ∈ W, ∀ z, ∀ v ∈ W, loss w z + ⟪g w z, v - w⟫ ≤ loss v z)) →
      ∀ w ∈ W, ∀ S S' : Fin n → Z, hammingAdj S S' →
        ‖(∑ i, g w (S i)) - ∑ i, g w (S' i)‖ ≤ 2 * (L : ℝ))
    := by
  let : Nonempty W := hW.to_subtype
  have hWc : IsCompact W :=
    Metric.isCompact_of_isClosed_isBounded hclosed
      (Metric.isBounded_iff.mpr ⟨(D : ℝ), fun x hx y hy => hdiam x hx y hy⟩)
  obtain ⟨w₀, hw₀mem, hw₀int⟩ := hfinite
  have bound (w) (hw : w ∈ W) (v) (hv : v ∈ W) (z : Z) :
      ‖loss w z - loss v z‖ ≤ (L : ℝ) * dist w v := by
    rw [← dist_eq_norm]
    exact (hlip z).dist_le_mul w hw v hv
  have hInt (w) (hw : w ∈ W) : Integrable (loss w) ν := by
    have hd : Integrable (loss w - loss w₀) ν :=
      Integrable.of_bound ((hmeas w hw).sub (hmeas w₀ hw₀mem)).aestronglyMeasurable _
        (Filter.Eventually.of_forall (bound w hw w₀ hw₀mem))
    simpa only [sub_add_cancel] using hd.add hw₀int
  have hContEmp : ∀ S : Fin n → Z, ContinuousOn (empiricalRisk loss S) W := by
    intro S
    unfold empiricalRisk
    exact ContinuousOn.const_mul
      (continuousOn_finsetSum Finset.univ (fun i _ => (hlip (S i)).continuousOn)) _
  have hRiskLip : LipschitzOnWith L (risk loss ν) W := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w hw w' hw'
    rw [dist_eq_norm, risk, risk, ← integral_sub (hInt w hw) (hInt w' hw')]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using!
      integral_mono ((hInt w hw).sub (hInt w' hw')).norm (integrable_const _) (bound w hw w' hw')
  have hContRisk := hRiskLip.continuousOn
  have minimum {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f W) :
      ∃ p : W, IsMinOn f W p := by
    obtain ⟨x, hx, h⟩ := hWc.exists_isMinOn hW hf
    exact ⟨⟨x, hx⟩, h⟩
  choose empMin hempMin using fun S => minimum (hContEmp S)
  obtain ⟨popMin, hpopMin⟩ := minimum hContRisk
  refine ⟨hWc, hInt, hContEmp, hContRisk, ⟨empMin, popMin, hempMin, hpopMin,
    fun S => integrable_subtype_of_continuousOn hWc (hContEmp S) (A S),
    fun S => integrable_subtype_of_continuousOn hWc hContRisk (A S), ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hcomp := integrable_subtype_of_continuousOn hWc hContRisk
      (A ∘ₘ Measure.pi (fun _ : Fin n ↦ ν))
    rw [Measure.comp_eq_comp_const_apply] at hcomp
    simpa only [Kernel.const_apply] using hcomp.integral_comp
  · intro S
    unfold excessEmpiricalRisk
    rw [(hempMin S).iInf_eq (empMin S).2]
  · unfold excessPopulationRisk
    rw [hpopMin.iInf_eq popMin.2]
  · intro u
    obtain ⟨x, hx⟩ := minimum (f := fun w => dist u w)
      (continuous_const.dist continuous_id).continuousOn
    refine ⟨x, fun v => isMinOn_iff.mp hx _ v.2, ?_⟩
    intro p hp
    have normal (q : W) (hq : IsMinOn (fun w => dist u w) W q) := by
      simp only [dist_eq_norm] at hq
      exact (norm_eq_iInf_iff_real_inner_le_zero hconvex q.2).mp (hq.iInf_eq q.2).symm
    have h₁ := normal p (isMinOn_iff.mpr fun v hv => hp ⟨v, hv⟩) x x.2
    have h₂ := normal x hx p p.2
    rw [← neg_sub (p : EuclideanSpace ℝ (Fin d)) x, inner_neg_right] at h₁
    have hself : ⟪(p : EuclideanSpace ℝ (Fin d)) - x, p - x⟫ ≤ 0 := by
      convert sub_nonpos.mpr (h₂.trans (neg_nonpos.mp h₁)) using 1
      rw [← inner_sub_left, sub_sub_sub_cancel_left]
    exact Subtype.ext (sub_eq_zero.mp (real_inner_self_nonpos.mp hself))
  · intro g hg _ w hw S S' hadj
    rcases hadj with rfl | ⟨i, hi⟩
    · rw [sub_self, norm_zero]
      positivity
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hj => by rw [hi j hj, sub_self]), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hg w hw _) (hg w hw _))

end CSLibExt.MachineLearning.PrivateConvexOptimization
