/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging
public import MathlibExt.Probability.ConditionalExpectation.ConditionalLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The noise of sampled Q-learning

A sampled update of Q-learning or TD(0) at a pair $i$ uses a reward $R$ and a next state $Y$ drawn
from a law $\kappa_i$ on $\mathbb R \times S$, independently of the past $\mathcal G$. Its noise is
the sampled target minus its conditional mean,
$$
w = R + \gamma g(Q, Y) - r_i - \gamma\sum_{s} p_i(s) g(Q, s),
$$
where $Q$ is the current estimate, $g(q, s)$ its summary at a state ($\max_a q(s, a)$ for
Q-learning, $q(s)$ for TD(0)), $r_i$ the mean reward and $p_i$ the law of the next state. For
$0 \le \gamma \le 1$ and $|g(q, s)| \le \|q\|$, the noise $w$ is centred noise given $\mathcal G$
with envelope $2\sigma_i^2 + 2\|Q\|^2$, where $\sigma_i^2$ is the variance of the reward.

* `centredTarget`: the noise $w$ as a function of $q$ and of the sample.
* `isCenteredNoise_centredTarget`: the noise contract, for any such summary.
* `measurable_centredTarget_of_le`: $w$ is measurable for any σ-algebra containing $\mathcal G$
  for which the sample is measurable.
* `isCenteredNoise_of_envelope_le`: the noise contract with a larger envelope.
* `maxAvailable`, `isCenteredNoise_maxAvailable`: the noise of sampled Q-learning with
  state-dependent action sets $U(s)$, on the pairs $\{(s, a) : a \in U(s)\}$.

## Proof

By `condLExp_comp_prod_ae_eq_lintegral_of_indep`, each conditional expectation given
$\mathcal G$ of a function of $Q$ and of the sample integrates against $\kappa_i$ with $Q$ held
fixed. For a fixed $q$, $w = (x - r_i) + \gamma(g(q, y) - c)$ with $c = \sum_s p_i(s) g(q, s)$, the
mean of $g(q, Y)$. So $w$ has mean $0$, its positive and negative parts have equal integrals, and
$w^2 \le 2(x - r_i)^2 + 2(g(q, y) - c)^2$, whose integral is at most $2\sigma_i^2 + 2\|q\|^2$
because a variance is at most a second moment.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7, pp. 198–199: the noise term of equation (28).
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.SampledNoise

open NoiseAveraging (IsCenteredNoise)

variable {P S : Type*} [Fintype P] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The centred sampled target. For a finite set $S$ of states with a σ-algebra, a measure
$\kappa$ on $\mathbb R \times S$, the joint law of a reward and a next state, a real $\gamma$, a
summary $g(q, s)$ of a vector $q \in \mathbb R^P$ at a state $s$, a vector $q$ and a sample
$(x, y) \in \mathbb R \times S$: the real number
$x + \gamma g(q, y) - r - \gamma \sum_{s} p(s) g(q, s)$, where $r = \int x\,d\kappa$ is the mean of
the reward, read as $0$ when the reward is not integrable, and $p(s)$ the mass of the next state
$s$ under $\kappa$.**

Source: introduced here, as notation. -/
noncomputable def centredTarget (κ : Measure (ℝ × S)) (γ : ℝ) (g : (P → ℝ) → S → ℝ) (q : P → ℝ)
    (z : ℝ × S) : ℝ :=
  z.1 + γ * g q z.2 - (∫ x, x.1 ∂κ) - γ * ∑ s, κ.real (univ ×ˢ {s}) * g q s

variable {κ : Measure (ℝ × S)} [IsProbabilityMeasure κ] {γ : ℝ} {g : (P → ℝ) → S → ℝ}

-- the summary at the sampled next state has the mean `∑ s, p(s) g(q, s)`
private theorem integral_summary (hgb : ∀ q s, |g q s| ≤ ‖q‖) (q : P → ℝ) :
    ∫ z, g q z.2 ∂κ = ∑ s, κ.real (univ ×ˢ {s}) * g q s := by
  have hint : Integrable (fun s ↦ g q s) (κ.map Prod.snd) :=
    Integrable.of_bound (C := ‖q‖) (Measurable.of_discrete).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hgb q s)
  rw [← integral_map measurable_snd.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
    integral_fintype hint]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply measurable_snd (measurableSet_singleton s)]
  congr 2
  ext z
  simp

omit [Fintype S] [MeasurableSingletonClass S] in
-- the reward is integrable when its square is
private theorem integrable_fst (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ) :
    Integrable (fun z : ℝ × S ↦ z.1) κ :=
  ((memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 h2).integrable one_le_two

omit [Fintype S] in
-- the summary at the sampled next state is bounded and measurable
private theorem integrable_summary [Finite S] (hgb : ∀ q s, |g q s| ≤ ‖q‖) (q : P → ℝ) :
    Integrable (fun z : ℝ × S ↦ g q z.2) κ :=
  Integrable.of_bound (C := ‖q‖)
    ((Measurable.of_discrete (f := fun s ↦ g q s)).comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hgb q z.2)

omit [Fintype P] [MeasurableSingletonClass S] [IsProbabilityMeasure κ] in
-- the centred target as a sum of two centred parts
private theorem centredTarget_eq (q : P → ℝ) (z : ℝ × S) :
    centredTarget κ γ g q z = (z.1 - ∫ x, x.1 ∂κ) +
      γ * (g q z.2 - ∑ s, κ.real (univ ×ˢ {s}) * g q s) := by
  rw [centredTarget]
  ring

-- the centred target is integrable with mean zero
private theorem integrable_centredTarget (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ)
    (hgb : ∀ q s, |g q s| ≤ ‖q‖) (q : P → ℝ) :
    Integrable (centredTarget κ γ g q) κ ∧ ∫ z, centredTarget κ γ g q z ∂κ = 0 := by
  have h1 := (integrable_fst h2).sub (integrable_const (μ := κ) (∫ x, x.1 ∂κ))
  have h3 := ((integrable_summary (κ := κ) hgb q).sub
    (integrable_const (μ := κ) (∑ s, κ.real (univ ×ˢ {s}) * g q s))).const_mul γ
  have hfun : centredTarget κ γ g q = fun z ↦ (z.1 - ∫ x, x.1 ∂κ) +
      γ * (g q z.2 - ∑ s, κ.real (univ ×ˢ {s}) * g q s) := funext (centredTarget_eq q)
  refine ⟨hfun ▸ h1.add h3, ?_⟩
  have hA : ∫ z, (z.1 - ∫ x, x.1 ∂κ) ∂κ = 0 := by
    rw [integral_sub (integrable_fst h2) (integrable_const _)]
    simp
  have hB : ∫ z, γ * (g q z.2 - ∑ s, κ.real (univ ×ˢ {s}) * g q s) ∂κ = 0 := by
    rw [integral_const_mul, integral_sub (integrable_summary hgb q) (integrable_const _),
      integral_summary hgb q]
    simp
  calc ∫ z, centredTarget κ γ g q z ∂κ = ∫ z, ((z.1 - ∫ x, x.1 ∂κ) +
        γ * (g q z.2 - ∑ s, κ.real (univ ×ˢ {s}) * g q s)) ∂κ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ centredTarget_eq q z)
    _ = ∫ z, (z.1 - ∫ x, x.1 ∂κ) ∂κ +
        ∫ z, γ * (g q z.2 - ∑ s, κ.real (univ ×ˢ {s}) * g q s) ∂κ := integral_add h1 h3
    _ = 0 := by rw [hA, hB, add_zero]

-- the second moment of the centred target
private theorem integral_centredTarget_sq_le (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hgb : ∀ q s, |g q s| ≤ ‖q‖) (q : P → ℝ) :
    ∫⁻ z, ENNReal.ofReal (centredTarget κ γ g q z ^ 2) ∂κ ≤
      ENNReal.ofReal (2 * ∫ z, (z.1 - ∫ x, x.1 ∂κ) ^ 2 ∂κ + 2 * ‖q‖ ^ 2) := by
  set r := ∫ x, x.1 ∂κ
  set c := ∑ s, κ.real (univ ×ˢ {s}) * g q s
  have hG := integrable_summary (κ := κ) hgb q
  have hGsq : Integrable (fun z : ℝ × S ↦ g q z.2 ^ 2) κ :=
    Integrable.of_bound (C := ‖q‖ ^ 2)
      (((Measurable.of_discrete (f := fun s ↦ g q s)).comp measurable_snd).pow_const 2
        ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgb q z.2) 2)
  have hX : Integrable (fun z : ℝ × S ↦ (z.1 - r) ^ 2) κ := by
    have : (fun z : ℝ × S ↦ (z.1 - r) ^ 2) =
        fun z ↦ z.1 ^ 2 - 2 * r * z.1 + r ^ 2 := funext fun z ↦ by ring
    rw [this]
    exact (h2.sub ((integrable_fst h2).const_mul _)).add (integrable_const _)
  have hY : Integrable (fun z : ℝ × S ↦ (g q z.2 - c) ^ 2) κ := by
    have : (fun z : ℝ × S ↦ (g q z.2 - c) ^ 2) =
        fun z ↦ g q z.2 ^ 2 - 2 * c * g q z.2 + c ^ 2 := funext fun z ↦ by ring
    rw [this]
    exact (hGsq.sub (hG.const_mul _)).add (integrable_const _)
  -- the variance of the summary is at most its second moment
  have hvar : ∫ z, (g q z.2 - c) ^ 2 ∂κ ≤ ‖q‖ ^ 2 := by
    have e : ∫ z, (g q z.2 - c) ^ 2 ∂κ = ∫ z, g q z.2 ^ 2 ∂κ - c ^ 2 := by
      have hsub := hGsq.sub (hG.const_mul (2 * c))
      calc ∫ z, (g q z.2 - c) ^ 2 ∂κ = ∫ z, ((g q z.2 ^ 2 - 2 * c * g q z.2) + c ^ 2) ∂κ :=
            integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
        _ = ∫ z, (g q z.2 ^ 2 - 2 * c * g q z.2) ∂κ + ∫ _z, c ^ 2 ∂κ :=
            integral_add hsub (integrable_const _)
        _ = (∫ z, g q z.2 ^ 2 ∂κ - 2 * c * ∫ z, g q z.2 ∂κ) + c ^ 2 := by
            rw [integral_sub hGsq (hG.const_mul _), integral_const_mul]
            simp
        _ = ∫ z, g q z.2 ^ 2 ∂κ - c ^ 2 := by
            rw [integral_summary hgb q]
            ring
    have hle : ∫ z, g q z.2 ^ 2 ∂κ ≤ ‖q‖ ^ 2 := by
      calc ∫ z, g q z.2 ^ 2 ∂κ ≤ ∫ _z, ‖q‖ ^ 2 ∂κ :=
            integral_mono hGsq (integrable_const _) fun z ↦
              by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb q z.2) 2
        _ = ‖q‖ ^ 2 := by simp
    nlinarith [sq_nonneg c]
  have hbound : ∀ z, centredTarget κ γ g q z ^ 2 ≤ 2 * (z.1 - r) ^ 2 + 2 * (g q z.2 - c) ^ 2 := by
    intro z
    rw [centredTarget_eq]
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (z.1 - r - γ * (g q z.2 - c)), sq_nonneg (g q z.2 - c),
      mul_le_mul_of_nonneg_right hγ2 (sq_nonneg (g q z.2 - c))]
  have hint : Integrable (fun z : ℝ × S ↦ 2 * (z.1 - r) ^ 2 + 2 * (g q z.2 - c) ^ 2) κ :=
    (hX.const_mul 2).add (hY.const_mul 2)
  calc ∫⁻ z, ENNReal.ofReal (centredTarget κ γ g q z ^ 2) ∂κ ≤
        ∫⁻ z, ENNReal.ofReal (2 * (z.1 - r) ^ 2 + 2 * (g q z.2 - c) ^ 2) ∂κ :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hbound z)
    _ = ENNReal.ofReal (∫ z, (2 * (z.1 - r) ^ 2 + 2 * (g q z.2 - c) ^ 2) ∂κ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * ∫ z, (z.1 - r) ^ 2 ∂κ + 2 * ‖q‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (hX.const_mul 2) (hY.const_mul 2), integral_const_mul,
          integral_const_mul]
        linarith

omit [Fintype P] [IsProbabilityMeasure κ] in
-- the centred target is measurable in the vector and the sample
private theorem measurable_centredTarget (hgm : ∀ s, Measurable fun q ↦ g q s) :
    Measurable fun x : (P → ℝ) × (ℝ × S) ↦ centredTarget κ γ g x.1 x.2 := by
  have hg : Measurable fun x : (P → ℝ) × S ↦ g x.1 x.2 :=
    measurable_from_prod_countable_left fun s ↦ hgm s
  have hg2 : Measurable fun x : (P → ℝ) × (ℝ × S) ↦ g x.1 x.2.2 :=
    hg.comp (measurable_fst.prodMk measurable_snd.snd)
  unfold centredTarget
  exact ((measurable_snd.fst.add (hg2.const_mul γ)).sub measurable_const).sub
    ((Finset.measurable_sum _ fun s _ ↦ ((hgm s).comp measurable_fst).const_mul _).const_mul γ)

/-- **The noise of a sampled target. Let $S$ be a finite set of states with measurable
singletons and $P$ a finite index set; let $\kappa$ be a probability measure on
$\mathbb R \times S$, the joint law of a reward and a next state, whose reward has a finite second
moment, with mean $r$ and variance $\sigma^2$, and let $0 \le \gamma \le 1$. Let $g(q, s)$ be a
summary of a vector $q \in \mathbb R^P$ at a state $s$, measurable in $q$, with
$|g(q, s)| \le \|q\|$ (the maximum norm). On a probability space, let $\mathcal G$ be a
sub-σ-algebra, $Q$ a $\mathcal G$-measurable random vector in $\mathbb R^P$, and $(R, Y)$ a
measurable random sample with law $\kappa$ independent of $\mathcal G$. Then
$w = R + \gamma g(Q, Y) - r - \gamma\sum_s p(s) g(Q, s)$, where $p(s)$ is the probability of the
next state $s$ under $\kappa$, is centred noise given $\mathcal G$ with envelope
$2\sigma^2 + 2\|Q\|^2$.**

Source: derived here. -/
theorem isCenteredNoise_centredTarget {Ω : Type*} {𝒢 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m0) {Q : Ω → P → ℝ}
    (hQ : Measurable[𝒢] Q) {R : Ω → ℝ} {Y : Ω → S} (hRY : Measurable fun ω ↦ (R ω, Y ω))
    (hlaw : μ.map (fun ω ↦ (R ω, Y ω)) = κ)
    (hind : Indep 𝒢 (MeasurableSpace.comap (fun ω ↦ (R ω, Y ω)) inferInstance) μ)
    (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hgm : ∀ s, Measurable fun q ↦ g q s) (hgb : ∀ q s, |g q s| ≤ ‖q‖) :
    IsCenteredNoise 𝒢 μ (fun ω ↦ centredTarget κ γ g (Q ω) (R ω, Y ω))
      (fun ω ↦ 2 * ∫ z, (z.1 - ∫ x, x.1 ∂κ) ^ 2 ∂κ + 2 * ‖Q ω‖ ^ 2) := by
  have hF := measurable_centredTarget (κ := κ) (γ := γ) hgm
  -- each conditional expectation integrates against `κ` with `Q` held fixed
  have hcond : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      μ⁻[fun ω ↦ φ (centredTarget κ γ g (Q ω) (R ω, Y ω)) | 𝒢] =ᵐ[μ]
        fun ω ↦ ∫⁻ z, φ (centredTarget κ γ g (Q ω) z) ∂κ := fun φ hφ ↦ by
    have := condLExp_comp_prod_ae_eq_lintegral_of_indep h𝒢 hQ hRY hind (hφ.comp hF)
    rwa [hlaw] at this
  refine ⟨?_, ?_⟩
  · filter_upwards [hcond (fun x ↦ ENNReal.ofReal (x ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))] with ω hω
    rw [hω]
    exact integral_centredTarget_sq_le h2 hγ0 hγ1 hgb (Q ω)
  · filter_upwards [hcond ENNReal.ofReal ENNReal.measurable_ofReal,
      hcond (fun x ↦ ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_neg)]
      with ω h1 h2'
    rw [h1, h2']
    obtain ⟨hint, h0⟩ := integrable_centredTarget (γ := γ) h2 hgb (Q ω)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_eq_zero] at h0
    exact (ENNReal.toReal_eq_toReal_iff' hint.lintegral_lt_top.ne
      hint.neg.lintegral_lt_top.ne).1 h0

omit [Fintype P] [IsProbabilityMeasure κ] in
/-- **The sampled target is measurable for the later σ-algebra. Let $S$ be a finite set of states
with measurable singletons, $\kappa$ a measure on $\mathbb R \times S$, $\gamma$ a real number and
$g(q, s)$ a summary of a vector $q \in \mathbb R^P$ at a state $s$, measurable in $q$ for every
state. For σ-algebras $\mathcal G \le \mathcal H$, a $\mathcal G$-measurable random vector $Q$ in
$\mathbb R^P$ and an $\mathcal H$-measurable random sample $(R, Y)$, the centred target
$R + \gamma g(Q, Y) - r - \gamma \sum_s p(s) g(Q, s)$ is $\mathcal H$-measurable.**

Source: derived here. -/
theorem measurable_centredTarget_of_le {Ω : Type*} {𝒢 ℋ : MeasurableSpace Ω} (h : 𝒢 ≤ ℋ)
    {Q : Ω → P → ℝ} (hQ : Measurable[𝒢] Q) {R : Ω → ℝ} {Y : Ω → S}
    (hRY : Measurable[ℋ] fun ω ↦ (R ω, Y ω)) (hgm : ∀ s, Measurable fun q ↦ g q s) :
    Measurable[ℋ] fun ω ↦ centredTarget κ γ g (Q ω) (R ω, Y ω) :=
  (measurable_centredTarget hgm).comp ((hQ.mono h le_rfl).prodMk hRY)

omit [Fintype P] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **A larger envelope. If $w$ is centred noise given a sub-σ-algebra $\mathcal G$ with envelope
$B$, and $B \le B'$ everywhere, then $w$ is centred noise given $\mathcal G$ with envelope $B'$.**

Source: derived here. -/
theorem isCenteredNoise_of_envelope_le {Ω : Type*} {𝒢 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {w B B' : Ω → ℝ} (hw : IsCenteredNoise 𝒢 μ w B) (hB : ∀ ω, B ω ≤ B' ω) :
    IsCenteredNoise 𝒢 μ w B' :=
  ⟨hw.condLExp_sq_le.trans (Filter.Eventually.of_forall fun ω ↦ ENNReal.ofReal_le_ofReal (hB ω)),
    hw.condLExp_pos_eq_neg⟩

section Available

variable {A : Type*} {U : S → Finset A}

/-- **Maximum over the available actions. For finite nonempty sets $U(s)$ of actions available
at each state $s$, a vector $q$ indexed by the pairs $(s, a)$ with $a \in U(s)$, and a state $s$:
$\max_{a \in U(s)} q(s, a)$.**

Source: introduced here, as notation. -/
noncomputable def maxAvailable (U : S → Finset A) (hU : ∀ s, (U s).Nonempty)
    (q : {p : S × A // p.2 ∈ U p.1} → ℝ) (s : S) : ℝ :=
  (U s).attach.sup' (hU s).attach fun a ↦ q ⟨(s, a.1), a.2⟩

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- the maximum over the available actions is bounded by the maximum norm
private theorem abs_maxAvailable_le [Fintype {p : S × A // p.2 ∈ U p.1}]
    (hU : ∀ s, (U s).Nonempty) (q : {p : S × A // p.2 ∈ U p.1} → ℝ) (s : S) :
    |maxAvailable U hU q s| ≤ ‖q‖ := by
  have hj : ∀ j, |q j| ≤ ‖q‖ := fun j ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm q j
  obtain ⟨a, ha⟩ := (hU s).attach
  rw [abs_le]
  constructor
  · have := Finset.le_sup' (fun a : {x // x ∈ U s} ↦ q ⟨(s, a.1), a.2⟩) ha
    have := neg_abs_le (q ⟨(s, a.1), a.2⟩)
    unfold maxAvailable
    linarith [hj ⟨(s, a.1), a.2⟩]
  · exact Finset.sup'_le _ _ fun b _ ↦ (le_abs_self _).trans (hj _)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- the maximum over the available actions is measurable in the vector
private theorem measurable_maxAvailable (hU : ∀ s, (U s).Nonempty) (s : S) :
    Measurable fun q : {p : S × A // p.2 ∈ U p.1} → ℝ ↦ maxAvailable U hU q s := by
  have := Finset.measurable_sup' (hU s).attach
    (f := fun (a : {x // x ∈ U s}) (q : {p : S × A // p.2 ∈ U p.1} → ℝ) ↦ q ⟨(s, a.1), a.2⟩)
    fun a _ ↦ measurable_pi_apply _
  convert this using 1
  funext q
  rw [Finset.sup'_apply]
  rfl

/-- **The noise of sampled Q-learning. Let $S$ be a finite set of states with measurable
singletons, $U(s)$ a finite nonempty set of actions available at each state $s$, and
$\mathcal P = \{(s, a) : a \in U(s)\}$, a finite set; let $0 \le \gamma \le 1$. For a pair $i$, let
$\kappa_i$ be a probability measure on $\mathbb R \times S$, the joint law of a reward and a next
state, whose reward has a finite second moment, with mean $r_i$ and variance $\sigma_i^2$; let
$p_i(s')$ be the probability of the next state $s'$. On a probability space, let
$\mathcal G \subseteq \mathcal H$ be sub-σ-algebras, $Q = (Q(j))_{j \in \mathcal P}$ a
$\mathcal G$-measurable random vector and $(R, Y)$ an $\mathcal H$-measurable random sample with law
$\kappa_i$ independent of $\mathcal G$. Then
$w = R + \gamma m(Y) - r_i - \gamma \sum_{s'} p_i(s') m(s')$, where
$m(s) = \max_{a \in U(s)} Q(s, a)$, is $\mathcal H$-measurable and is centred noise given
$\mathcal G$ with envelope $2\sigma_i^2 + 2\max_{j} Q(j)^2$.**

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning
16 (1994), Section 7, pp. 198–199, the noise term of equation (28), in substance. -/
theorem isCenteredNoise_maxAvailable [Fintype {p : S × A // p.2 ∈ U p.1}]
    (hU : ∀ s, (U s).Nonempty) {Ω : Type*} {𝒢 ℋ m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h𝒢ℋ : 𝒢 ≤ ℋ) (hℋ : ℋ ≤ m0)
    {Q : Ω → {p : S × A // p.2 ∈ U p.1} → ℝ} (hQ : Measurable[𝒢] Q) {R : Ω → ℝ} {Y : Ω → S}
    (hRY : Measurable[ℋ] fun ω ↦ (R ω, Y ω)) (hlaw : μ.map (fun ω ↦ (R ω, Y ω)) = κ)
    (hind : Indep 𝒢 (MeasurableSpace.comap (fun ω ↦ (R ω, Y ω)) inferInstance) μ)
    (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Measurable[ℋ] (fun ω ↦ centredTarget κ γ (maxAvailable U hU) (Q ω) (R ω, Y ω)) ∧
      IsCenteredNoise 𝒢 μ (fun ω ↦ centredTarget κ γ (maxAvailable U hU) (Q ω) (R ω, Y ω))
        (fun ω ↦ 2 * ∫ z, (z.1 - ∫ x, x.1 ∂κ) ^ 2 ∂κ + 2 * ‖Q ω‖ ^ 2) :=
  ⟨measurable_centredTarget_of_le h𝒢ℋ hQ hRY (measurable_maxAvailable hU),
    isCenteredNoise_centredTarget (h𝒢ℋ.trans hℋ) hQ (hRY.mono hℋ le_rfl) hlaw hind h2 hγ0 hγ1
      (measurable_maxAvailable hU) (abs_maxAvailable_le hU)⟩

end Available

end Cslib.MachineLearning.StochasticApproximation.SampledNoise
