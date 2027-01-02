/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.BilinearClasses.DiscrepancyConcentration

/-!
# Tests for simultaneous discrepancy concentration in BiLin-UCB

The examples hold for every discrepancy function:

* a discrepancy that does not depend on the transition has no exceptional batch of size $m \ge 1$
  at a nonnegative threshold;
* a batch with law $\mu^{\otimes m}$ and a history with one value satisfy the sampling hypothesis
  of the theorem, with the constant kernel;
* the simultaneous concentration theorem at the failure level $\delta = 1/4$; this example assumes
  the uniform convergence, the sampling hypothesis and the measurability of the exceptional sets.
-/

namespace Cslib.MachineLearning.BilinearClasses.DiscrepancyConcentrationTest

open Cslib.MachineLearning.BilinearClasses MeasureTheory ProbabilityTheory

variable {𝓗 O : Type*} [MeasurableSpace O]

/-- If the discrepancy $\ell_f(o, g) = \varphi(g)$ does not depend on the transition $o$, then for a
probability law $\mu$, a batch size $m \ge 1$ and a threshold $c \ge 0$ no batch is exceptional. -/
example (ℓ : 𝓗 → O → 𝓗 → ℝ) (f : 𝓗) (μ : Measure O) [IsProbabilityMeasure μ] (φ : 𝓗 → ℝ)
    (hφ : ∀ o g, ℓ f o g = φ g) {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) :
    exceptionalBatches (m := m) ℓ f μ c = ∅ := by
  ext D
  simp only [exceptionalBatches, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists, not_lt]
  intro g
  have hm' : ((Fintype.card (Fin m) : ℕ) : ℝ) ≠ 0 := by simp [hm.ne']
  simp only [hφ, MathlibExt.Probability.FiniteProbability.sampleMean,
    MathlibExt.Probability.Causality.popMean, CSLibExt.MachineLearning.GeneralizationBounds.risk,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, integral_const, probReal_univ, one_smul]
  rw [mul_div_cancel_left₀ _ hm', sub_self, abs_zero]
  exact hc

/-- A batch $D$ with law $\mu^{\otimes m}$ and a history with a single value satisfy the sampling
hypothesis: the joint law of the history and the batch is the law of the history composed with the
constant kernel $\mu^{\otimes m}$. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure O)
    [IsProbabilityMeasure μ] {m : ℕ} (D : Ω → Fin m → O) (hD : Measurable D)
    (hlaw : P.map D = Measure.pi fun _ ↦ μ) :
    P.map (fun ω ↦ ((), D ω)) =
      P.map (fun _ ↦ ()) ⊗ₘ Kernel.const Unit (Measure.pi fun _ : Fin m ↦ μ) := by
  rw [Measure.compProd_const, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod,
    ← hlaw, Measure.map_map measurable_prodMk_left hD]
  rfl

/-- With uniform convergence, $T \ge 1$ rounds and $H \ge 1$ stages, batches that are i.i.d. from
the law determined by the history, and measurable exceptional sets, the probability that some
batch is exceptional at the threshold $\varepsilon_{\mathrm{gen}} \operatorname{conf}(1 / (4TH))$
is at most $1/4$. -/
example {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℓ : 𝓗 → O → 𝓗 → ℝ} {m T H : ℕ} {εgen : ℝ} {conf : ℝ → ℝ}
    (hconv : HasUniformConvergence ℓ m εgen conf) (hT : 0 < T) (hH : 0 < H)
    (G : ℕ → ℕ → Ω → Γ) (hG : ∀ t h, Measurable (G t h)) (F : ℕ → ℕ → Γ → 𝓗)
    (M : ℕ → ℕ → Γ → Measure O) [∀ t h γ, IsProbabilityMeasure (M t h γ)]
    (κ : ℕ → ℕ → Kernel Γ (Fin m → O)) (hκ : ∀ t h γ, κ t h γ = Measure.pi fun _ ↦ M t h γ)
    (D : ℕ → ℕ → Ω → Fin m → O) (hD : ∀ t h, Measurable (D t h))
    (hlaw : ∀ t < T, ∀ h < H, P.map (fun ω ↦ (G t h ω, D t h ω)) = P.map (G t h) ⊗ₘ κ t h)
    (hE : ∀ t < T, ∀ h < H, MeasurableSet {p : Γ × (Fin m → O) |
      p.2 ∈ exceptionalBatches ℓ (F t h p.1) (M t h p.1) (εgen * conf (1 / 4 / (T * H)))}) :
    P {ω | ∃ t < T, ∃ h < H, D t h ω ∈
        exceptionalBatches ℓ (F t h (G t h ω)) (M t h (G t h ω)) (εgen * conf (1 / 4 / (T * H)))} ≤
      ENNReal.ofReal (1 / 4) :=
  measure_exists_discrepancy_gt_le P hconv hT hH (by norm_num) (by norm_num) G hG F M κ hκ D hD
    hlaw hE

end Cslib.MachineLearning.BilinearClasses.DiscrepancyConcentrationTest
