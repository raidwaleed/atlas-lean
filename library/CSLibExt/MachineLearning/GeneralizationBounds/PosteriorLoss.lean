/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.PACBayes

/-!
# Expected and empirical loss of a posterior

PAC-Bayes bounds compare two losses of a randomized predictor: a hypothesis $h$ is drawn from a
law $Q$ on a set $H$, the posterior, and then used on an example $z$. Its loss on $z$ is the mean
$\ell(Q, z) = \int \ell(h, z)\,dQ(h)$. The generalization loss $L_D(Q)$ and the training loss
$L_S(Q)$ of $Q$ are the expected risk under a law $D$ on examples and the empirical risk on a sample
$S = (z_1, \dots, z_m)$ of this loss. For a jointly measurable loss with values in $[0, 1]$ and a
probability measure $Q$ they are also the means under $Q$ of the risks of the hypotheses,
$L_D(Q) = \int L_D(h)\,dQ(h)$ and $L_S(Q) = \int L_S(h)\,dQ(h)$, and all of them lie in $[0, 1]$.

* `CSLibExt.MachineLearning.GeneralizationBounds.posteriorLoss`: the loss $\ell(Q, z)$.
* `CSLibExt.MachineLearning.GeneralizationBounds.risk_posteriorLoss` and
  `CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk_posteriorLoss`: $L_D(Q)$ and
  $L_S(Q)$ are the means under $Q$ of $L_D(h)$ and $L_S(h)$.
* `CSLibExt.MachineLearning.GeneralizationBounds.posteriorLoss_mem_Icc`,
  `CSLibExt.MachineLearning.GeneralizationBounds.risk_posteriorLoss_mem_Icc` and
  `CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk_posteriorLoss_mem_Icc`: the three
  losses lie in $[0, 1]$.
* `CSLibExt.MachineLearning.GeneralizationBounds.measurable_posteriorLoss`: the loss of $Q$ is
  measurable in the example.

The expected and empirical risks are those of the module on uniform deviations for finite classes,
applied to the loss $z \mapsto \ell(Q, z)$, so that $L_D(Q)$ and $L_S(Q)$ need no further names.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press (2014), <https://doi.org/10.1017/CBO9781107298019>.
-/

@[expose] public section

open MeasureTheory Set Function

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- **Loss of a posterior: for sets $H$ and $Z$, a loss $\ell : H \times Z \to \mathbb R$, a measure
$Q$ on $H$ and an example $z \in Z$, the loss of $Q$ on $z$ is
$\ell(Q, z) = \int \ell(h, z)\,dQ(h)$.** For a probability measure $D$ on $Z$ and a sample
$S \in Z^m$, the generalization loss $L_D(Q)$ and the training loss $L_S(Q)$ of $Q$ are the
expected and the empirical risk of the loss $z \mapsto \ell(Q, z)$ at $Q$.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014), Section 31.1; introduced here, as notation. -/
noncomputable def posteriorLoss (ℓ : H → Z → ℝ) (Q : Measure H) (z : Z) : ℝ :=
  ∫ h, ℓ h z ∂Q

variable {ℓ : H → Z → ℝ}

-- A jointly measurable loss with values in `[0, 1]` is integrable on the product of two
-- probability measures.
private theorem integrable_uncurry_swap (D : Measure Z) [IsProbabilityMeasure D] (Q : Measure H)
    [IsProbabilityMeasure Q] (hℓ : Measurable (uncurry ℓ)) (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1) :
    Integrable (uncurry fun z h ↦ ℓ h z) (D.prod Q) := by
  refine Integrable.of_bound (hℓ.comp measurable_swap).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ ?_)
  change ‖ℓ p.2 p.1‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hℓ01 p.2 p.1).1], (hℓ01 p.2 p.1).2⟩

-- For a fixed example, a jointly measurable loss with values in `[0, 1]` is integrable in the
-- hypothesis.
private theorem integrable_loss (Q : Measure H) [IsProbabilityMeasure Q]
    (hℓ : Measurable (uncurry ℓ)) (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1) (z : Z) :
    Integrable (fun h ↦ ℓ h z) Q := by
  refine Integrable.of_bound (hℓ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    1 (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hℓ01 h z).1], (hℓ01 h z).2⟩

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to \mathbb R$
and a finite measure $Q$ on $H$, the loss $z \mapsto \ell(Q, z) = \int \ell(h, z)\,dQ(h)$ of $Q$ is
measurable.**

Source: derived here. -/
theorem measurable_posteriorLoss (hℓ : Measurable (uncurry ℓ)) (Q : Measure H) [IsFiniteMeasure Q] :
    Measurable (posteriorLoss ℓ Q) :=
  (hℓ.stronglyMeasurable.integral_prod_left (μ := Q)).measurable

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to [0, 1]$, a
probability measure $Q$ on $H$ and an example $z \in Z$, the loss
$\ell(Q, z) = \int \ell(h, z)\,dQ(h)$ lies in $[0, 1]$.**

Source: derived here. -/
theorem posteriorLoss_mem_Icc (hℓ : Measurable (uncurry ℓ)) (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1)
    (Q : Measure H) [IsProbabilityMeasure Q] (z : Z) : posteriorLoss ℓ Q z ∈ Icc 0 1 :=
  MathlibExt.Probability.PACBayes.risk_mem_Icc Q (ℓ := fun z h ↦ ℓ h z)
    (hℓ.comp measurable_swap) (fun z h ↦ hℓ01 h z) z

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to [0, 1]$, a
probability measure $D$ on $Z$ and a probability measure $Q$ on $H$, the generalization loss of $Q$,
the expected risk $L_D(Q) = \int \ell(Q, z)\,dD(z)$ of the loss
$\ell(Q, z) = \int \ell(h, z)\,dQ(h)$, is the mean $\int L_D(h)\,dQ(h)$ of the expected risks
$L_D(h) = \int \ell(h, z)\,dD(z)$.**

Source: derived here, by Fubini's theorem. -/
theorem risk_posteriorLoss (hℓ : Measurable (uncurry ℓ)) (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1)
    (D : Measure Z) [IsProbabilityMeasure D] (Q : Measure H) [IsProbabilityMeasure Q] :
    risk (posteriorLoss ℓ) D Q = ∫ h, risk ℓ D h ∂Q :=
  integral_integral_swap (integrable_uncurry_swap D Q hℓ hℓ01)

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to [0, 1]$, a
probability measure $Q$ on $H$, an integer $m \ge 1$ and a sample $S = (z_1, \dots, z_m) \in Z^m$,
the training loss of $Q$, the empirical risk $L_S(Q) = \frac1m \sum_{i \le m} \ell(Q, z_i)$ of the
loss $\ell(Q, z) = \int \ell(h, z)\,dQ(h)$, is the mean $\int L_S(h)\,dQ(h)$ of the empirical risks
$L_S(h) = \frac1m \sum_{i \le m} \ell(h, z_i)$.**

Source: derived here. -/
theorem empiricalRisk_posteriorLoss (hℓ : Measurable (uncurry ℓ))
    (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1) (Q : Measure H) [IsProbabilityMeasure Q] {m : ℕ} [NeZero m]
    (S : Fin m → Z) : empiricalRisk (posteriorLoss ℓ) S Q = ∫ h, empiricalRisk ℓ S h ∂Q := by
  simp only [empiricalRisk, posteriorLoss]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_loss Q hℓ hℓ01 (S i)]

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to [0, 1]$, a
probability measure $D$ on $Z$ and a probability measure $Q$ on $H$, the generalization loss
$L_D(Q) = \int \ell(Q, z)\,dD(z)$, with $\ell(Q, z) = \int \ell(h, z)\,dQ(h)$, lies in $[0, 1]$.**

Source: derived here. -/
theorem risk_posteriorLoss_mem_Icc (hℓ : Measurable (uncurry ℓ)) (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1)
    (D : Measure Z) [IsProbabilityMeasure D] (Q : Measure H) [IsProbabilityMeasure Q] :
    risk (posteriorLoss ℓ) D Q ∈ Icc 0 1 :=
  MathlibExt.Probability.PACBayes.risk_mem_Icc D (ℓ := fun (_ : Unit) z ↦ posteriorLoss ℓ Q z)
    ((measurable_posteriorLoss hℓ Q).comp measurable_snd)
    (fun _ z ↦ posteriorLoss_mem_Icc hℓ hℓ01 Q z) ()

/-- **For measurable spaces $H$ and $Z$, a jointly measurable loss $\ell : H \times Z \to [0, 1]$, a
probability measure $Q$ on $H$, an integer $m \ge 1$ and a sample $S = (z_1, \dots, z_m) \in Z^m$,
the training loss $L_S(Q) = \frac1m \sum_{i \le m} \ell(Q, z_i)$, with
$\ell(Q, z) = \int \ell(h, z)\,dQ(h)$, lies in $[0, 1]$.**

Source: derived here. -/
theorem empiricalRisk_posteriorLoss_mem_Icc (hℓ : Measurable (uncurry ℓ))
    (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1) (Q : Measure H) [IsProbabilityMeasure Q] {m : ℕ} [NeZero m]
    (S : Fin m → Z) : empiricalRisk (posteriorLoss ℓ) S Q ∈ Icc 0 1 := by
  rw [empiricalRisk, one_div]
  exact MathlibExt.Probability.PACBayes.empiricalRisk_mem_Icc
    (ℓ := fun (_ : Unit) z ↦ posteriorLoss ℓ Q z) (fun _ z ↦ posteriorLoss_mem_Icc hℓ hℓ01 Q z)
    (Nat.pos_of_ne_zero (NeZero.ne m)) () S

end CSLibExt.MachineLearning.GeneralizationBounds
