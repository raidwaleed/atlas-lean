/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.InstrumentMeasurementErrorModel

/-!
# Identification with nonclassical measurement error from an instrument

The wanted identification theorem for the nonclassical measurement error model with an
instrument, `WantedExt.Economics.InstrumentMeasurementErrorModel.Model`, for two models over
the same supports, outcome reference measure, function space and location functional. Equal
observed densities of the outcome and measurement given the instrument, for instrument laws
with the same null sets, determine the solution of the first equation; equal instrument laws
in addition determine the solution of the second. Both up to sets of probability zero.
-/

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.NonclassicalMeasurementErrorIdentification

open WantedExt.Economics.InstrumentMeasurementErrorModel

attribute [local instance] Measure.Subtype.measureSpace

/-- **Identification of models with nonclassical measurement error from an instrument.**
Let $m_1$ and $m_2$ be two nonclassical measurement error models with an instrument
(Assumptions 1–5) for the outcome $Y$, measurement $X$, latent regressor $T = X^*$ and
instrument $Z$, with the same supports $\mathcal X, \mathcal X^* \subseteq \mathbb R^n$ and
$\mathcal Z \subseteq \mathbb R^k$, the same dominating measure $\mu$ on the outcomes, the same
choice $G$ of $L^1$ or bounded $L^1$ in the injectivity assumption and the same known
location functional $M$; in both models $M$ returns $t$ on every function almost everywhere
equal to the measurement density given $t$.

1. *First equation (conditional data).* Suppose the laws of $Z$ under the two models have
   the same null sets, and the observed densities $f_{YX\mid Z}(y, x \mid z)$ agree almost
   everywhere for the product of $\mu$, Lebesgue measure on $\mathcal X$ and the law of $Z$.
   Then the solution $(f_{Y\mid X^*}, f_{X\mid X^*}, f_{X^*\mid Z})$ is the same up to sets of
   probability zero: the outcome densities $f_{Y\mid X^*}(y \mid t)$ agree almost everywhere
   for the product of $\mu$ and the law of $X^*$; the measurement densities
   $f_{X\mid X^*}(x \mid t)$ agree almost everywhere for the product of Lebesgue measure on
   $\mathcal X$ and the law of $X^*$; and any conditional densities $f_{X^*\mid Z}(t \mid z)$
   of the two models agree almost everywhere for the product of Lebesgue measure on
   $\mathcal X^*$ and the law of $Z$.
2. *Second equation (joint data).* Suppose the law of $Z$ is the same under both models and
   the observed densities $f_{YX\mid Z}$ agree as in item 1; together these fix the observed
   joint law of $(Y, X, Z)$, the density $f_{YXZ}$ of the second equation. Then the solution
   $(f_{YX^*}, f_{X\mid X^*}, f_{Z\mid X^*})$ is the same up to sets of probability zero: the
   measurement densities agree as in item 1; any joint densities $f_{YX^*}(y, t)$ of the two
   models agree almost everywhere for the product of $\mu$ and Lebesgue measure on
   $\mathcal X^*$; and any conditional densities $f_{Z\mid X^*}(z \mid t)$ of the two models
   agree almost everywhere for the product of Lebesgue measure on $\mathcal Z$ and the law
   of $X^*$.

The laws of $X^*$ and $Z$ in the conclusions are taken under $m_1$; the statements for $m_2$
follow by exchanging the models, since the hypotheses are symmetric.

Source: [Y. Hu and S. M. Schennach, *Instrumental variable treatment of nonclassical
measurement error models* (Section 2, Theorem 1 with equations (5)–(9) and footnote 4;
Appendix, the proof of Theorem 1 with equations (12)–(19), footnotes 6–9, and Lemma 1 with
its proof)][hu2008instrumental]. -/
public theorem_wanted conditionalDensities_ae_eq_of_observed_ae_eq {Y : Type}
    [MeasurableSpace Y] {n k : ℕ} {μ : Measure Y} {X T : Set (Fin n → ℝ)}
    {Z : Set (Fin k → ℝ)} {G : Space} {M : (X → ℝ) → Fin n → ℝ}
    (m₁ m₂ : Model μ X T Z G M) :
    (m₁.P.map (fun p => p.2.2.2) ≪ m₂.P.map (fun p => p.2.2.2) →
      m₂.P.map (fun p => p.2.2.2) ≪ m₁.P.map (fun p => p.2.2.2) →
      Function.uncurry m₁.yxGivenZ.f
        =ᵐ[(μ.prod volume).prod (m₁.P.map fun p => p.2.2.2)]
          Function.uncurry m₂.yxGivenZ.f →
      (Function.uncurry m₁.yGivenT.f =ᵐ[μ.prod (m₁.P.map fun p => p.2.2.1)]
        Function.uncurry m₂.yGivenT.f) ∧
      (Function.uncurry m₁.xGivenT.f =ᵐ[volume.prod (m₁.P.map fun p => p.2.2.1)]
        Function.uncurry m₂.xGivenT.f) ∧
      (∀ (c₁ : ConditionalDensity m₁.P (fun p => p.2.2.1) (fun p => p.2.2.2) volume)
        (c₂ : ConditionalDensity m₂.P (fun p => p.2.2.1) (fun p => p.2.2.2) volume),
        Function.uncurry c₁.f =ᵐ[volume.prod (m₁.P.map fun p => p.2.2.2)]
          Function.uncurry c₂.f)) ∧
    (m₁.P.map (fun p => p.2.2.2) = m₂.P.map (fun p => p.2.2.2) →
      Function.uncurry m₁.yxGivenZ.f
        =ᵐ[(μ.prod volume).prod (m₁.P.map fun p => p.2.2.2)]
          Function.uncurry m₂.yxGivenZ.f →
      (Function.uncurry m₁.xGivenT.f =ᵐ[volume.prod (m₁.P.map fun p => p.2.2.1)]
        Function.uncurry m₂.xGivenT.f) ∧
      (∀ (j₁ : ConditionalDensity m₁.P (fun p => (p.1, p.2.2.1)) (fun _ => ()) (μ.prod volume))
        (j₂ : ConditionalDensity m₂.P (fun p => (p.1, p.2.2.1)) (fun _ => ()) (μ.prod volume)),
        (fun q => j₁.f q ()) =ᵐ[μ.prod volume] fun q => j₂.f q ()) ∧
      (∀ (w₁ : ConditionalDensity m₁.P (fun p => p.2.2.2) (fun p => p.2.2.1) volume)
        (w₂ : ConditionalDensity m₂.P (fun p => p.2.2.2) (fun p => p.2.2.1) volume),
        Function.uncurry w₁.f =ᵐ[volume.prod (m₁.P.map fun p => p.2.2.1)]
          Function.uncurry w₂.f))

end WantedExt.Economics.NonclassicalMeasurementErrorIdentification
