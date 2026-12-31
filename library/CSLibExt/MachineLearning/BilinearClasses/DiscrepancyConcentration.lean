/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Simultaneous discrepancy concentration in BiLin-UCB

BiLin-UCB, the algorithm of bilinear classes, collects in each round $t < T$ and at each stage
$h < H$ a batch of $m$ observed transitions, drawn independently from a law that depends on the
hypothesis $f_t$ chosen for the round. It compares hypotheses through the sample means of a
discrepancy function on these batches. How likely is it that every one of these sample means is
close to its expected value, for every round, stage and hypothesis at once?

* `exceptionalBatches`: the batches on which the sample mean $L_{D,f}(g)$ of the discrepancy of some
  candidate $g$ is farther than a threshold from its expectation $L_{\mu,f}(g)$ under a law $\mu$ of
  the transitions.
* `HasUniformConvergence`: for each hypothesis $f$, each probability law $\mu$ and each failure
  level $0 < \eta < 1/2$, an i.i.d. batch from $\mu$ is exceptional at the threshold
  $\varepsilon_{\mathrm{gen}} \operatorname{conf}(\eta)$ with outer probability at most $\eta$.
* `measure_exists_discrepancy_gt_le`: for $T,H \ge 1$ and $0 < \delta < 1/3$, assume uniform
  convergence, a measurable history determining each hypothesis and law, measurable batches
  conditionally i.i.d. from those laws and jointly measurable exceptional sets. With probability at
  least $1-\delta$, no batch is exceptional at the threshold
  $\varepsilon_{\mathrm{gen}} \operatorname{conf}(\delta/(TH))$.

**Reading.** Given the history before a collection, the hypothesis and the law of the new batch
are fixed, so the single-batch bound applies with failure level $\delta / (TH)$; averaging over the
history keeps the bound, and a union bound over the $TH$ batches gives $\delta$.

## Conventions

Rounds $t = 0, \dots, T - 1$ and stages $h = 0, \dots, H - 1$ are counted from $0$. A batch of
size $m$ is a map from $\{0, \dots, m - 1\}$ to the transitions, and an i.i.d. batch from $\mu$
has the product law $\mu^{\otimes m}$. The history before the collection at stage $h$ of round $t$
is a random element of a measurable space; the joint law of the history and the batch is the law of
the history composed with a Markov kernel from the histories to the batches.

## References

* [S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear
  classes: a structural framework for provable generalization in RL* (Assumption 5.1,
  Lemma 5.1)][du2021bilinear], arXiv:2103.10897v3.
-/

@[expose] public section

namespace Cslib.MachineLearning.BilinearClasses

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.FiniteProbability (sampleMean)
open CSLibExt.MachineLearning.GeneralizationBounds (risk)

variable {𝓗 O : Type*} [MeasurableSpace O]

/-- **The exceptional batches of a hypothesis and a law at a threshold: for a discrepancy function
$\ell$, which gives for each hypothesis $f$ a real $\ell_f(o, g)$ for every observed transition $o$
and every candidate hypothesis $g$, a hypothesis $f$, a probability law $\mu$ of the transitions
and a real threshold $c$, the set of batches $D = (o_1, \dots, o_m)$ of size $m$ on which some
candidate $g$ has $|L_{D,f}(g) - L_{\mu,f}(g)| > c$, where
$L_{D,f}(g) = \frac1m \sum_{j=1}^m \ell_f(o_j, g)$ is the sample mean and
$L_{\mu,f}(g) = \mathbb E_{o \sim \mu}[\ell_f(o, g)]$ the expectation.** For $m = 0$ the sample
mean is $0$, and the expectation of a non-integrable function is $0$.

Source: [S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear
classes: a structural framework for provable generalization in RL* (Assumption
5.1)][du2021bilinear]. -/
def exceptionalBatches {m : ℕ} (ℓ : 𝓗 → O → 𝓗 → ℝ) (f : 𝓗) (μ : Measure O)
    [IsProbabilityMeasure μ] (c : ℝ) : Set (Fin m → O) :=
  {D | ∃ g, c < |sampleMean (fun j ↦ ℓ f (D j) g) - risk (fun g o ↦ ℓ f o g) μ g|}

/-- **Uniform convergence of the discrepancies for batches of size $m$: for a real number
$\varepsilon_{\mathrm{gen}}$ and a real function $\operatorname{conf}$ of the failure level, for
every hypothesis $f$, every probability law $\mu$ of the transitions and every $0 < \eta < 1/2$, an
i.i.d. batch $D$ of size $m$ from $\mu$ satisfies
$|L_{D,f}(g) - L_{\mu,f}(g)| \le \varepsilon_{\mathrm{gen}} \operatorname{conf}(\eta)$ for every
candidate $g$, except on a set of outer probability at most $\eta$.**

Source: [S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear
classes: a structural framework for provable generalization in RL* (Assumption
5.1)][du2021bilinear]. -/
def HasUniformConvergence (ℓ : 𝓗 → O → 𝓗 → ℝ) (m : ℕ) (εgen : ℝ) (conf : ℝ → ℝ) : Prop :=
  ∀ (f : 𝓗) (μ : Measure O) [IsProbabilityMeasure μ] (η : ℝ), 0 < η → η < 1 / 2 →
    Measure.pi (fun _ : Fin m ↦ μ) (exceptionalBatches ℓ f μ (εgen * conf η)) ≤ ENNReal.ofReal η

-- A union bound over `T * H` events, each of probability at most `δ / (T * H)`.
private theorem measure_exists_lt_lt_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T H : ℕ} {δ : ℝ} (hT : 0 < T) (hH : 0 < H) (A : ℕ → ℕ → Set Ω)
    (hA : ∀ t < T, ∀ h < H, P (A t h) ≤ ENNReal.ofReal (δ / (T * H))) :
    P {ω | ∃ t < T, ∃ h < H, ω ∈ A t h} ≤ ENNReal.ofReal δ := by
  have hTH : (0 : ℝ) < T * H := by positivity
  have hunion : {ω | ∃ t < T, ∃ h < H, ω ∈ A t h} = ⋃ t ∈ range T, ⋃ h ∈ range H, A t h := by
    ext ω
    simp
  rw [hunion]
  calc P (⋃ t ∈ range T, ⋃ h ∈ range H, A t h)
      ≤ ∑ t ∈ range T, P (⋃ h ∈ range H, A t h) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ range T, ∑ _h ∈ range H, ENNReal.ofReal (δ / (T * H)) := by
        refine sum_le_sum fun t ht ↦ (measure_biUnion_finset_le _ _).trans ?_
        exact sum_le_sum fun h hh ↦ hA t (mem_range.1 ht) h (mem_range.1 hh)
    _ = ENNReal.ofReal δ := by
        rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
        rw [show ((T : ENNReal) * H) = ENNReal.ofReal (T * H) by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]]
        rw [← ENNReal.ofReal_mul hTH.le, mul_div_cancel₀ _ hTH.ne']

/-- **Simultaneous discrepancy concentration in BiLin-UCB: let $\ell$ be a discrepancy function with
uniform convergence for batches of size $m$, with $\varepsilon_{\mathrm{gen}}$ and
$\operatorname{conf}$, and run $T \ge 1$ rounds of $H \ge 1$ stages on a probability space. Before
the collection at stage $h$ of round $t$ there is a history $G_{t,h}$, a measurable random element
of a measurable space $\Gamma$, which determines the hypothesis $f_{t,h} = F_{t,h}(G_{t,h})$ and the
probability law $\mu_{t,h} = M_{t,h}(G_{t,h})$ of the transitions. The batch $D_{t,h}$ of size $m$
is measurable and i.i.d. from $\mu_{t,h}$ given the history: for a Markov kernel $\kappa_{t,h}$ from
$\Gamma$ to the batches with $\kappa_{t,h}(\gamma) = M_{t,h}(\gamma)^{\otimes m}$, the joint law of
$(G_{t,h}, D_{t,h})$ is the law of $G_{t,h}$ composed with $\kappa_{t,h}$. Let $0 < \delta < 1/3$
and $b = \varepsilon_{\mathrm{gen}} \operatorname{conf}(\delta / (TH))$, and suppose that for every
$t < T$ and $h < H$ the set of pairs $(\gamma, D)$ such that $D$ is exceptional for
$F_{t,h}(\gamma)$ and $M_{t,h}(\gamma)$ at the threshold $b$ is measurable. Then with probability at
least $1 - \delta$, every round $t < T$, stage $h < H$ and candidate $g$ satisfy
$|L_{D_{t,h},f_{t,h}}(g) - L_{\mu_{t,h},f_{t,h}}(g)| \le b$.** The measurability of the exceptional
set is assumed because it is a union over all candidates, which need not be measurable; without it
the probability of the event need not be the mean over the histories of the probabilities of its
sections.

Source: [S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear
classes: a structural framework for provable generalization in RL* (Lemma 5.1)][du2021bilinear].
-/
theorem measure_exists_discrepancy_gt_le {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {ℓ : 𝓗 → O → 𝓗 → ℝ} {m T H : ℕ} {εgen δ : ℝ}
    {conf : ℝ → ℝ} (hconv : HasUniformConvergence ℓ m εgen conf) (hT : 0 < T) (hH : 0 < H)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) (G : ℕ → ℕ → Ω → Γ) (hG : ∀ t h, Measurable (G t h))
    (F : ℕ → ℕ → Γ → 𝓗) (M : ℕ → ℕ → Γ → Measure O) [∀ t h γ, IsProbabilityMeasure (M t h γ)]
    (κ : ℕ → ℕ → Kernel Γ (Fin m → O)) (hκ : ∀ t h γ, κ t h γ = Measure.pi fun _ ↦ M t h γ)
    (D : ℕ → ℕ → Ω → Fin m → O) (hD : ∀ t h, Measurable (D t h))
    (hlaw : ∀ t < T, ∀ h < H, P.map (fun ω ↦ (G t h ω, D t h ω)) = P.map (G t h) ⊗ₘ κ t h)
    (hE : ∀ t < T, ∀ h < H, MeasurableSet {p : Γ × (Fin m → O) |
      p.2 ∈ exceptionalBatches ℓ (F t h p.1) (M t h p.1) (εgen * conf (δ / (T * H)))}) :
    P {ω | ∃ t < T, ∃ h < H, D t h ω ∈
        exceptionalBatches ℓ (F t h (G t h ω)) (M t h (G t h ω)) (εgen * conf (δ / (T * H)))} ≤
      ENNReal.ofReal δ := by
  set η : ℝ := δ / (T * H) with hη
  have hTH : (0 : ℝ) < T * H := by positivity
  have hη0 : 0 < η := div_pos hδ0 hTH
  have hη1 : η < 1 / 2 := by
    have h1 : (1 : ℝ) ≤ T * H := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      nlinarith
    calc η ≤ δ := div_le_self hδ0.le h1
      _ < 1 / 2 := by linarith
  refine measure_exists_lt_lt_le P hT hH (fun t h ↦ {ω | D t h ω ∈
    exceptionalBatches ℓ (F t h (G t h ω)) (M t h (G t h ω)) (εgen * conf η)}) ?_
  intro t ht h hh
  have : IsMarkovKernel (κ t h) := ⟨fun γ ↦ by rw [hκ]; infer_instance⟩
  have hψ : Measurable fun ω ↦ (G t h ω, D t h ω) := (hG t h).prodMk (hD t h)
  change P ((fun ω ↦ (G t h ω, D t h ω)) ⁻¹' {p : Γ × (Fin m → O) |
    p.2 ∈ exceptionalBatches ℓ (F t h p.1) (M t h p.1) (εgen * conf η)}) ≤ _
  rw [← Measure.map_apply hψ (hE t ht h hh), hlaw t ht h hh,
    Measure.compProd_apply (hE t ht h hh)]
  calc ∫⁻ γ, κ t h γ (Prod.mk γ ⁻¹' {p : Γ × (Fin m → O) |
        p.2 ∈ exceptionalBatches ℓ (F t h p.1) (M t h p.1) (εgen * conf η)}) ∂P.map (G t h)
      ≤ ∫⁻ _, ENNReal.ofReal η ∂P.map (G t h) := lintegral_mono fun γ ↦ by
        rw [hκ]
        exact hconv (F t h γ) (M t h γ) η hη0 hη1
    _ = ENNReal.ofReal η := by rw [lintegral_const, measure_univ, mul_one]

end Cslib.MachineLearning.BilinearClasses
