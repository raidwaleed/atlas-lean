/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMDP
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic

/-!
# Linear MDPs with an integral bound on the transition measures

An episodic Markov decision process with measurable state and action spaces $S$ and $A$ and $H$
stages is given here by the joint laws $J_h(\cdot \mid x, a)$ of the reward and the next state,
probability kernels from $S \times A$ to $[0, 1] \times S$. They define the next-state laws
$\mathcal{P}_h(D \mid x, a) = J_h([0, 1] \times D \mid x, a)$, the mean rewards
$m_h(x, a) = \int r \, J_h(dr, dx' \mid x, a)$ and the Bellman backups
$(\mathbb{B}_h V)(x, a) = \int (r + V(x')) \, J_h(dr, dx' \mid x, a)$. In the linear MDP of Jin,
Yang and Wang, a feature map $\phi : S \times A \to \mathbb{R}^d$ with $\|\phi(x, a)\|_2 \le 1$,
vectors $\theta_h$ and $d$ signed measures $\mu_h^{(i)}$ with densities $\psi_h^{(i)}$ with respect
to a common reference measure $\nu$ give $\mathcal{P}_h(\cdot \mid x, a) = \phi(x, a)^\top \mu_h$
and $m_h(x, a) = \phi(x, a)^\top \theta_h$, under $\|\theta_h\|_2 \le \sqrt d$ and
$\int_S \|\psi_h(x')\|_2 \, \nu(dx') \le \sqrt d$. For $V_{\max}>0$, the backup of a measurable
$V : S \to [0, V_{\max}]$ is $\phi^\top w_h(V)$, with $w_h(V) = \theta_h + \int_S V \, d\mu_h$ and
$\|w_h(V)\|_2 \le (1 + V_{\max}) \sqrt d$.

* `nextLaw`, `meanReward`, `backup`, `backup_eq`: the next-state law, the mean reward and the
  Bellman backup, with $\mathbb{B}_h V = m_h + \int V \, d\mathcal{P}_h$ for bounded measurable $V$.
* `IsIntegralBoundStage`, `IsLinearMDPIntegralBound`: the linear MDP with an integral bound on the
  transition measures.
* `IsLinearMDPIntegralBound.isLinearMDP`: the next-state laws and the mean rewards form a linear
  MDP in the sense of `IsLinearMDP`; the bound on the total masses follows from the integral bound.
* `backupWeight`, `norm_backupWeight_le`, `backup_eq_inner_and_norm_backupWeight_le`: the Bellman
  backup is linear in the features, with a weight of norm at most $(1 + V_{\max}) \sqrt d$.

**Reading.** Under the integral bound, a measurable value function in $[0,c]$, $c>0$, has a linear
backup with a weight of norm at most $(1+c)\sqrt d$.

## Implementation notes

The joint law is a kernel to $\mathbb{R} \times S$ that puts all its mass on $[0, 1] \times S$, so
that the rewards of the data stay real numbers. The signed measures $\mu_h^{(i)}$ are given by their
densities $\psi_h^{(i)}$ with respect to the reference measure $\nu$, as `ν.withDensityᵥ`; the norm
of the integral bound is taken inside the integral. Stages are numbered from $0$.

## References

* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR
  139, §2.1, §2.2 and §4.2, Definition 4.3; supplement, §E.2, Lemma E.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

variable {S A ι : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype ι] {H : ℕ}

/-- **The next-state law of stage $h$ is the second marginal of the joint law:
$\mathcal{P}_h(D \mid x, a) = J_h(\mathbb{R} \times D \mid x, a)$ for every measurable
$D \subseteq S$.** Let $S$ and $A$ be measurable spaces of states and actions, $H$ the number of
stages and, at a stage $h$, $J_h(\cdot \mid x, a)$ the joint law of the reward and the next state at
the state $x$ and action $a$, a kernel from $S \times A$ to $\mathbb{R} \times S$. When
$J_h(\cdot \mid x, a)$ puts all its mass on $[0, 1] \times S$, the next-state law is
$J_h([0, 1] \times D \mid x, a)$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §2.2, (2.7). -/
noncomputable def nextLaw (J : Fin H → Kernel (S × A) (ℝ × S)) (h : Fin H) : Kernel (S × A) S :=
  (J h).map Prod.snd

/-- **The mean reward of stage $h$ at $(x, a)$ is $m_h(x, a) = \int r \, J_h(dr, dx' \mid x, a)$.**
Let $S$ and $A$ be measurable spaces of states and actions, $H$ the number of stages and, at a stage
$h$, $J_h(\cdot \mid x, a)$ the joint law of the reward and the next state at the state $x$ and
action $a$, a kernel from $S \times A$ to $\mathbb{R} \times S$. The integral is the Bochner
integral, which is $0$ when the reward is not integrable.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §2.1, (2.3). -/
noncomputable def meanReward (J : Fin H → Kernel (S × A) (ℝ × S)) (h : Fin H) (xa : S × A) : ℝ :=
  ∫ p, p.1 ∂(J h xa)

/-- **The Bellman backup of $V : S \to \mathbb{R}$ at stage $h$ is
$(\mathbb{B}_h V)(x, a) = \int (r + V(x')) \, J_h(dr, dx' \mid x, a)$.** Let $S$ and $A$ be
measurable spaces of states and actions, $H$ the number of stages and, at a stage $h$,
$J_h(\cdot \mid x, a)$ the joint law of the reward and the next state at the state $x$ and action
$a$, a kernel from $S \times A$ to $\mathbb{R} \times S$. The integral is the Bochner integral,
which is $0$ when the integrand is not integrable.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §2.1, (2.4). -/
noncomputable def backup (J : Fin H → Kernel (S × A) (ℝ × S)) (h : Fin H) (V : S → ℝ)
    (xa : S × A) : ℝ :=
  ∫ p, (p.1 + V p.2) ∂(J h xa)

/-- **A stage with joint law $J$ is linear with feature map $\phi$, reference measure $\nu$, vector
$\theta$ and densities $\psi$ when each coordinate $\psi^{(i)}$ is $\nu$-integrable,
$J(\mathbb{R} \times D \mid x, a) = \sum_{i} \phi(x, a)_i \, \mu^{(i)}(D)$ for every measurable
$D \subseteq S$, where $\mu^{(i)}$ is the signed measure with density $\psi^{(i)}$ with respect to
$\nu$, $\int r \, J(dr, dx' \mid x, a) = \phi(x, a)^\top \theta$ for every $(x, a)$,
$\|\theta\|_2 \le \sqrt d$ and $\int_S \|\psi(x')\|_2 \, \nu(dx') \le \sqrt d$.** Here $S$ and $A$
are measurable spaces, $\iota$ is a finite set with $d$ elements,
$\phi : S \times A \to \mathbb{R}^d$, $\theta \in \mathbb{R}^d$, $\psi : S \to \mathbb{R}^d$, $\nu$
is a measure on $S$ and $J$ is a kernel from $S \times A$ to $\mathbb{R} \times S$. The norm is
inside the integral. For a kernel not assumed to be Markov, the set mass in the transition identity
is read as a real number, with infinite mass read as $0$. A nonintegrable reward has integral $0$ by
convention.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §4.2, Definition 4.3, (4.4). -/
structure IsIntegralBoundStage (ν : Measure S) (J : Kernel (S × A) (ℝ × S))
    (φ : S × A → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) (ψ : S → EuclideanSpace ℝ ι) :
    Prop where
  /-- Every coordinate of the densities is integrable. -/
  integrable : ∀ i, Integrable (fun x => ψ x i) ν
  /-- The next-state law is linear in the features. -/
  transition_eq : ∀ xa B, MeasurableSet B →
    (J xa).real (univ ×ˢ B) = ∑ i, φ xa i * ν.withDensityᵥ (fun x => ψ x i) B
  /-- The mean reward is linear in the features. -/
  reward_eq : ∀ xa, ∫ p, p.1 ∂(J xa) = ⟪φ xa, θ⟫_ℝ
  /-- The reward vector $\theta$ has norm at most $\sqrt d$, with $d$ the number of indices. -/
  norm_le : ‖θ‖ ≤ √(Fintype.card ι)
  /-- The densities satisfy the integral bound. -/
  integral_norm_le : ∫ x, ‖ψ x‖ ∂ν ≤ √(Fintype.card ι)

/-- **Kernels $J_1, \ldots, J_H$ from $S \times A$ to $\mathbb{R} \times S$ form a linear MDP with
an integral bound and feature map $\phi : S \times A \to \mathbb{R}^d$ when every
$J_h(\cdot \mid x, a)$ is a probability measure with $J_h([0, 1] \times S \mid x, a) = 1$,
$\|\phi(x, a)\|_2 \le 1$ for every $(x, a)$, and some measure $\nu$ on $S$ makes every stage linear:
for every $h$ there are $\theta_h \in \mathbb{R}^d$ and densities $\psi_h : S \to \mathbb{R}^d$ with
$J_h$ linear with feature map $\phi$, reference measure $\nu$, vector $\theta_h$ and densities
$\psi_h$.** Here $S$ and $A$ are measurable spaces and $\iota$ is a finite set with $d$ elements.
The joint law $J_h$ is a probability kernel to $[0, 1] \times S$, written on $\mathbb{R} \times S$;
it need not be a product of its marginals. The signed measures $\mu_h^{(i)}$ have densities
$\psi_h^{(i)}$ with respect to the common reference measure $\nu$, and
$\int_S \|\psi_h(x')\|_2 \, \nu(dx') \le \sqrt d$; with counting measure the integral is a sum.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §2.1, (2.3) and (2.4), §2.2, Definition 2.1, (2.7), and §4.2, Definition
4.3, (4.4). -/
def IsLinearMDPIntegralBound (J : Fin H → Kernel (S × A) (ℝ × S))
    (φ : S × A → EuclideanSpace ℝ ι) : Prop :=
  (∀ h, IsMarkovKernel (J h)) ∧ (∀ h xa, J h xa (Icc (0 : ℝ) 1 ×ˢ univ) = 1) ∧
    (∀ xa, ‖φ xa‖ ≤ 1) ∧
    ∃ ν : Measure S, ∀ h, ∃ θ ψ, IsIntegralBoundStage ν (J h) φ θ ψ

-- The rewards of the joint law lie in `[0, 1]` almost surely.
private theorem ae_fst_mem {J : Fin H → Kernel (S × A) (ℝ × S)} {φ : S × A → EuclideanSpace ℝ ι}
    (hL : IsLinearMDPIntegralBound J φ) (h : Fin H) (xa : S × A) :
    ∀ᵐ p ∂(J h xa), p.1 ∈ Icc (0 : ℝ) 1 := by
  have := (hL.1 h).isProbabilityMeasure xa
  have hm : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set S)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h1 := hL.2.1 h xa
  have : (J h xa) (Icc (0 : ℝ) 1 ×ˢ univ)ᶜ = 0 := by
    rw [measure_compl hm (measure_ne_top _ _), h1, measure_univ, tsub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with p hp
  by_contra hc
  exact hp fun hp' => hc hp'.1

/-- **Let $J_1, \ldots, J_H$ form a linear MDP with an integral bound and feature map $\phi$ on
measurable spaces $S$ and $A$, with $\iota$ a finite set, and let $V : S \to \mathbb{R}$ be
measurable with $|V| \le C$. Then
$(\mathbb{B}_h V)(x, a) = m_h(x, a) + \int_S V(x') \, \mathcal{P}_h(dx' \mid x, a)$ at every stage
$h$ and every $(x, a)$.**

Source: derived here. -/
theorem backup_eq {J : Fin H → Kernel (S × A) (ℝ × S)} {φ : S × A → EuclideanSpace ℝ ι}
    (hL : IsLinearMDPIntegralBound J φ) (h : Fin H) {V : S → ℝ} (hV : Measurable V) {C : ℝ}
    (hC : ∀ x, |V x| ≤ C) (xa : S × A) :
    backup J h V xa = meanReward J h xa + ∫ x, V x ∂(nextLaw J h xa) := by
  have := (hL.1 h).isProbabilityMeasure xa
  have hi1 : Integrable (fun p : ℝ × S => p.1) (J h xa) := by
    refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    filter_upwards [ae_fst_mem hL h xa] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
  have hi2 : Integrable (fun p : ℝ × S => V p.2) (J h xa) :=
    Integrable.of_bound (hV.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [backup, integral_add hi1 hi2, meanReward, nextLaw, Kernel.map_apply _ measurable_snd,
    integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]

/-- **If kernels $J_1, \ldots, J_H$ from $S \times A$ to $\mathbb{R} \times S$ form a linear MDP
with an integral bound and feature map $\phi : S \times A \to \mathbb{R}^d$, for measurable spaces
$S$ and $A$ and a finite set $\iota$ with $d$ elements, then the next-state laws $\mathcal{P}_h$ and
the mean rewards $m_h$ form a linear MDP with feature map $\phi$: every
$\mathcal{P}_h(\cdot \mid x, a)$ is a probability measure, every $m_h$ is measurable with values in
$[0, 1]$, $\|\phi(x, a)\|_2 \le 1$, and every stage is linear with the signed measures $\mu_h^{(i)}$
of densities $\psi_h^{(i)}$ and the vectors $\theta_h$, the vector of total masses having norm at
most $\sqrt d$.**

Source: derived here. -/
theorem IsLinearMDPIntegralBound.isLinearMDP {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDPIntegralBound J φ) :
    IsLinearMDP (nextLaw J) (meanReward J) φ := by
  have hP : ∀ h xa, IsProbabilityMeasure (nextLaw J h xa) := fun h xa => by
    have := (hL.1 h).isProbabilityMeasure xa
    rw [nextLaw, Kernel.map_apply _ measurable_snd]
    infer_instance
  refine ⟨hP, fun h => ?_, fun h xa => ?_, hL.2.2.1, fun h => ?_⟩
  · exact (StronglyMeasurable.integral_kernel (κ := J h) (f := fun p : ℝ × S => p.1)
      measurable_fst.stronglyMeasurable).measurable
  · have := (hL.1 h).isProbabilityMeasure xa
    refine ⟨integral_nonneg_of_ae ((ae_fst_mem hL h xa).mono fun p hp => hp.1), ?_⟩
    calc meanReward J h xa ≤ ∫ _p, (1 : ℝ) ∂(J h xa) := integral_mono_of_nonneg
          ((ae_fst_mem hL h xa).mono fun p hp => hp.1) (integrable_const _)
          ((ae_fst_mem hL h xa).mono fun p hp => hp.2)
      _ = 1 := by simp
  · obtain ⟨ν, hν⟩ := hL.2.2.2
    obtain ⟨θ, ψ, hst⟩ := hν h
    refine ⟨fun i => ν.withDensityᵥ fun x => ψ x i, θ, ⟨fun xa B hB => ?_,
      fun xa => hst.reward_eq xa, ?_, hst.norm_le⟩⟩
    · rw [nextLaw, Kernel.map_apply _ measurable_snd, measureReal_def,
        Measure.map_apply measurable_snd hB,
        show Prod.snd ⁻¹' B = (univ : Set ℝ) ×ˢ B by ext; simp, ← measureReal_def,
        hst.transition_eq xa B hB]
    · have hψ : Integrable ψ ν := integrable_piLp_iff.2 hst.integrable
      have heq : (WithLp.toLp 2 fun i => (ν.withDensityᵥ fun x => ψ x i) univ :
          EuclideanSpace ℝ ι) = ∫ x, ψ x ∂ν := by
        ext i
        rw [eval_integral_piLp hst.integrable i]
        simp [withDensityᵥ_apply (hst.integrable i) MeasurableSet.univ]
      rw [heq]
      exact (norm_integral_le_integral_norm _).trans hst.integral_norm_le

-- The density of the next-state law of a linear stage at the state-action pair `xa`.
private noncomputable def density (φ : S × A → EuclideanSpace ℝ ι) (ψ : S → EuclideanSpace ℝ ι)
    (xa : S × A) (x : S) : ℝ :=
  ∑ i, φ xa i * ψ x i

-- The density is integrable.
private theorem integrable_density {ν : Measure S} {J : Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι} {ψ : S → EuclideanSpace ℝ ι}
    (hst : IsIntegralBoundStage ν J φ θ ψ) (xa : S × A) : Integrable (density φ ψ xa) ν :=
  integrable_finsetSum _ fun i _ => (hst.integrable i).const_mul _

-- The next-state law gives each measurable set the integral of the density over it.
private theorem real_nextLaw_eq {ν : Measure S} {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι} {ψ : S → EuclideanSpace ℝ ι}
    {h : Fin H} (hst : IsIntegralBoundStage ν (J h) φ θ ψ) (xa : S × A) {B : Set S}
    (hB : MeasurableSet B) : (nextLaw J h xa).real B = ∫ x in B, density φ ψ xa x ∂ν := by
  rw [nextLaw, Kernel.map_apply _ measurable_snd, measureReal_def,
    Measure.map_apply measurable_snd hB, show Prod.snd ⁻¹' B = (univ : Set ℝ) ×ˢ B by ext; simp,
    ← measureReal_def, hst.transition_eq xa B hB]
  unfold density
  rw [integral_finsetSum _ fun i _ => ((hst.integrable i).const_mul _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [withDensityᵥ_apply (hst.integrable i) hB, integral_const_mul]

-- The density is nonnegative almost everywhere.
private theorem ae_density_nonneg {ν : Measure S} {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι} {ψ : S → EuclideanSpace ℝ ι}
    {h : Fin H} (hst : IsIntegralBoundStage ν (J h) φ θ ψ) (xa : S × A) :
    0 ≤ᵐ[ν] density φ ψ xa :=
  ae_nonneg_of_forall_setIntegral_nonneg (integrable_density hst xa) fun B hB _ => by
    rw [← real_nextLaw_eq hst xa hB]; exact measureReal_nonneg

-- The next-state law is the measure with this density.
private theorem nextLaw_eq_withDensity {ν : Measure S} {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDPIntegralBound J φ) {θ : EuclideanSpace ℝ ι}
    {ψ : S → EuclideanSpace ℝ ι} {h : Fin H} (hst : IsIntegralBoundStage ν (J h) φ θ ψ)
    (xa : S × A) :
    nextLaw J h xa = ν.withDensity fun x => ENNReal.ofReal (density φ ψ xa x) := by
  have := (hL.1 h).isProbabilityMeasure xa
  have hP : IsProbabilityMeasure (nextLaw J h xa) := by
    rw [nextLaw, Kernel.map_apply _ measurable_snd]
    infer_instance
  refine Measure.ext fun B hB => ?_
  rw [withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_density hst xa).integrableOn (ae_restrict_of_ae (ae_density_nonneg hst xa)),
    ← real_nextLaw_eq hst xa hB, ofReal_measureReal (measure_ne_top _ _)]

-- Integrals of bounded measurable functions against the next-state law, through the density.
private theorem integral_nextLaw_eq {ν : Measure S} {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDPIntegralBound J φ) {θ : EuclideanSpace ℝ ι}
    {ψ : S → EuclideanSpace ℝ ι} {h : Fin H} (hst : IsIntegralBoundStage ν (J h) φ θ ψ)
    (xa : S × A) {V : S → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    ∫ x, V x ∂(nextLaw J h xa) = ∑ i, φ xa i * ∫ x, V x * ψ x i ∂ν := by
  rw [nextLaw_eq_withDensity hL hst xa, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_density hst xa).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hae : (fun x => (ENNReal.ofReal (density φ ψ xa x)).toReal • V x) =ᵐ[ν]
      fun x => ∑ i, φ xa i * (V x * ψ x i) := by
    filter_upwards [ae_density_nonneg hst xa] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, density, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ i, Integrable (fun x => V x * ψ x i) ν := fun i =>
    (hst.integrable i).bdd_mul hV.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [integral_congr_ae hae, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- **The weight of $V : S \to \mathbb{R}$ for a vector $\theta \in \mathbb{R}^d$, densities
$\psi : S \to \mathbb{R}^d$ and a measure $\nu$ on $S$ is the vector $w(V)$ with coordinates
$w_i(V)=\theta_i+\int_S V \psi^{(i)} \, d\nu$.** Here $S$ is a measurable space and $\iota$ a finite
set with $d$ elements. Each scalar integral is taken separately and is $0$ if its own integrand is
not integrable.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, (E.1) to (E.3). -/
noncomputable def backupWeight (ν : Measure S) (θ : EuclideanSpace ℝ ι)
    (ψ : S → EuclideanSpace ℝ ι) (V : S → ℝ) : EuclideanSpace ℝ ι :=
  θ + WithLp.toLp 2 fun i => ∫ x, V x * ψ x i ∂ν

/-- **For a stage with joint law $J$ that is linear with feature map $\phi$, reference measure
$\nu$, vector $\theta$ and densities $\psi$, on measurable spaces $S$ and $A$ with $\iota$ a finite
set with $d$ elements, and for $c \ge 0$ and a measurable $V : S \to [0, c]$, the weight satisfies
$\|w(V)\|_2 \le (1 + c) \sqrt d$.**

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, Lemma E.1 (first bound). -/
theorem norm_backupWeight_le {ν : Measure S} {J : Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι} {ψ : S → EuclideanSpace ℝ ι}
    (hst : IsIntegralBoundStage ν J φ θ ψ) {c : ℝ} (hc : 0 ≤ c) {V : S → ℝ} (hV : Measurable V)
    (hVb : ∀ x, V x ∈ Icc 0 c) :
    ‖backupWeight ν θ ψ V‖ ≤ (1 + c) * √(Fintype.card ι) := by
  have hψ : Integrable ψ ν := integrable_piLp_iff.2 hst.integrable
  have hVψ : Integrable (fun x => V x • ψ x) ν := integrable_piLp_iff.2 fun i => by
    simpa using (hst.integrable i).bdd_mul hV.aestronglyMeasurable (c := c)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hVb x).1]; exact (hVb x).2)
  have heq : (WithLp.toLp 2 fun i => ∫ x, V x * ψ x i ∂ν : EuclideanSpace ℝ ι) =
      ∫ x, V x • ψ x ∂ν := by
    ext i
    rw [eval_integral_piLp (integrable_piLp_iff.1 hVψ) i]
    simp
  have h1 : ‖∫ x, V x • ψ x ∂ν‖ ≤ c * √(Fintype.card ι) := by
    calc ‖∫ x, V x • ψ x ∂ν‖ ≤ ∫ x, ‖V x • ψ x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, c * ‖ψ x‖ ∂ν := by
          refine integral_mono hVψ.norm (hψ.norm.const_mul c) fun x => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hVb x).1]
          exact mul_le_mul_of_nonneg_right (hVb x).2 (norm_nonneg _)
      _ = c * ∫ x, ‖ψ x‖ ∂ν := integral_const_mul _ _
      _ ≤ c * √(Fintype.card ι) := mul_le_mul_of_nonneg_left hst.integral_norm_le hc
  rw [backupWeight, heq]
  calc ‖θ + ∫ x, V x • ψ x ∂ν‖ ≤ ‖θ‖ + ‖∫ x, V x • ψ x ∂ν‖ := norm_add_le _ _
    _ ≤ √(Fintype.card ι) + c * √(Fintype.card ι) := add_le_add hst.norm_le h1
    _ = (1 + c) * √(Fintype.card ι) := by ring

/-- **Let $J_1, \ldots, J_H$ form a linear MDP with an integral bound and feature map
$\phi : S \times A \to \mathbb{R}^d$, on measurable spaces $S$ and $A$ with $\iota$ a finite set
with $d$ elements, let stage $h$ be linear with reference measure $\nu$, vector $\theta_h$ and
densities $\psi_h$, and let $V_{\max} > 0$ and $V : S \to [0, V_{\max}]$ be measurable. Then
$(\mathbb{B}_h V)(x, a) = \phi(x, a)^\top w_h(V)$ for every $(x, a)$, with
$w_h(V) = \theta_h + \int_S V \, d\mu_h$, and $\|w_h(V)\|_2 \le (1 + V_{\max}) \sqrt d$.** Here
$\int_S V \, d\mu_h$ is the vector of the integrals of $V$ against the $d$ signed measures
$\mu_h^{(i)}$ of densities $\psi_h^{(i)}$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Definition 4.3; supplement, §E.2, (E.1) to (E.3) and Lemma E.1 (first
bound). -/
theorem backup_eq_inner_and_norm_backupWeight_le {J : Fin H → Kernel (S × A) (ℝ × S)}
    {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDPIntegralBound J φ) {ν : Measure S}
    {h : Fin H} {θ : EuclideanSpace ℝ ι} {ψ : S → EuclideanSpace ℝ ι}
    (hst : IsIntegralBoundStage ν (J h) φ θ ψ) {Vmax : ℝ} (hVmax : 0 < Vmax) {V : S → ℝ}
    (hV : Measurable V) (hVb : ∀ x, V x ∈ Icc 0 Vmax) :
    (∀ xa, backup J h V xa = ⟪φ xa, backupWeight ν θ ψ V⟫_ℝ) ∧
      ‖backupWeight ν θ ψ V‖ ≤ (1 + Vmax) * √(Fintype.card ι) := by
  have hC : ∀ x, |V x| ≤ Vmax := fun x => by rw [abs_of_nonneg (hVb x).1]; exact (hVb x).2
  refine ⟨fun xa => ?_, norm_backupWeight_le hst hVmax.le hV hVb⟩
  rw [backup_eq hL h hV hC xa, integral_nextLaw_eq hL hst xa hV hC, meanReward,
    hst.reward_eq xa, backupWeight, inner_add_right]
  congr 1
  simp [PiLp.inner_apply, mul_comm]

end Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI
