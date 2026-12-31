/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.QuantMutationSelection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The alpha model of the effect-size–frequency relationship

For a polygenic trait, the alpha model ties the mean squared allelic effect of a causal variant to
its derived-allele frequency $x$ through a single exponent $\alpha$, with mean squared effect
proportional to $(x(1 - x))^{\alpha}$. Under Gaussian stabilizing selection on the trait, a causal
allele has underdominant genotype fitnesses whose strength grows with its squared effect.

## Main definitions

* `traitValue`: the additive polygenic trait value.
* `meanSqEffect`, `IsAlphaModel`: the mean squared effect at a frequency and the alpha model.
* `expectedHeritability`: the expected heritability contributed per variant.
* `stabilizingFitness`: Gaussian stabilizing fitness centred at the population mean.
* `underdominanceCoeff`, `underdominantFitness`: the underdominance coefficient and the genotype
  fitnesses of a causal allele.

## References

* [E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and
  modern data*][koch2021maintenance] (not read; unverified)
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Biology.PopulationGenetics.Classical.QuantMutationSelection (Params)

namespace Domains.Biology.StatisticalGenetics.EffectSizeAlphaModel

/-- **Polygenic trait value.** For $L$ loci with allelic effects $\beta_l$, maternal and paternal
genotypes $g_{l,m}, g_{l,p} \in \{0, 1\}$ (the number of derived alleles each parent transmits at
locus $l$) and environmental noise $e$, the trait value is
$z = \sum_{l=1}^{L} \beta_l (g_{l,m} + g_{l,p}) + e$. With no loci ($L = 0$) it is $e$.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
def traitValue {L : ℕ} (β : Fin L → ℝ) (gm gp : Fin L → Fin 2) (e : ℝ) : ℝ :=
  ∑ l, β l * (((gm l : ℕ) : ℝ) + ((gp l : ℕ) : ℝ)) + e

/-- **Mean squared effect at a frequency.** Let $\kappa(x)$ be the law of the allelic effect
$\beta$ of a causal variant whose derived allele has frequency $x$. The mean squared effect at
$x$ is $\mathbb{E}[\beta^2 \mid x] = \int \beta^2 \, \kappa(x)(d\beta)$. When $\beta^2$ is not
integrable for $\kappa(x)$, the integral is read as $0$. Giving the conditional law of the effect
as a measure $\kappa(x)$ for each frequency is introduced here.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
noncomputable def meanSqEffect (κ : ℝ → Measure ℝ) (x : ℝ) : ℝ :=
  ∫ b, b ^ 2 ∂κ x

/-- **Alpha model.** For the laws $\kappa(x)$ of the allelic effect $\beta$ of a causal variant at
derived-allele frequency $x$ and a real exponent $\alpha$, the alpha model posits
$\mathbb{E}[\beta^2 \mid x] \propto (x(1 - x))^{\alpha}$ (`meanSqEffect`): there is a constant
$c > 0$ with $\mathbb{E}[\beta^2 \mid x] = c\,(x(1 - x))^{\alpha}$ for every
$x \in (0, 1)$. Frequencies outside $(0, 1)$ are not constrained. Taking the proportionality
constant positive is introduced here.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
def IsAlphaModel (κ : ℝ → Measure ℝ) (α : ℝ) : Prop :=
  ∃ c > 0, ∀ x ∈ Ioo (0 : ℝ) 1, meanSqEffect κ x = c * (x * (1 - x)) ^ α

/-- **Expected heritability contributed per variant.** For the laws $\kappa(x)$ of the allelic
effect $\beta$ of a causal variant at derived-allele frequency $x$, the expected heritability
contributed per variant is $\mathbb{E}[2x(1 - x)\beta^2 \mid x] = \int 2x(1 - x)\beta^2 \,
\kappa(x)(d\beta)$; the page reads $2x(1 - x)\beta^2$ as the additive variance of a biallelic
variant with effect $\beta$ at Hardy–Weinberg equilibrium. When the integrand is not integrable for
$\kappa(x)$, the integral is read as $0$.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
noncomputable def expectedHeritability (κ : ℝ → Measure ℝ) (x : ℝ) : ℝ :=
  ∫ b, 2 * x * (1 - x) * b ^ 2 ∂κ x

/-- **Gaussian stabilizing fitness centred at the population mean.** For a selection width
$V_S > 0$, the width of the parameters $P$ of the continuum-of-alleles model, and a population
mean trait value $M$, an individual with trait value $z$ has fitness
$w(z) = \exp\left(-(M - z)^2 / (2V_S)\right)$, the Gaussian fitness
$u \mapsto \exp(-u^2 / (2V_S))$ (`Params.fitness`) at the deviation $u = z - M$.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
noncomputable def stabilizingFitness (P : Params) (M z : ℝ) : ℝ :=
  P.fitness (z - M)

/-- **Underdominance coefficient.** Under Gaussian stabilizing selection of width $V_S > 0$ (the
width of the parameters $P$), a causal allele with effect $\beta$ has underdominance coefficient
$s_{ud} = -\beta^2 / (2V_S)$, the selection coefficient of the heterozygote for a rare allele.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
noncomputable def underdominanceCoeff (P : Params) (β : ℝ) : ℝ :=
  -β ^ 2 / (2 * P.Vs)

/-- **Underdominant genotype fitnesses.** For a causal allele with effect $\beta$ at frequency $x$
under Gaussian stabilizing selection of width $V_S$ (the width of the parameters $P$), the
genotype carrying $k \in \{0, 1, 2\}$ copies of the derived allele has fitness
$w_k = 1 + s_{ud}\,(k - 2x)^2$ with the underdominance coefficient $s_{ud} = -\beta^2 / (2V_S)$
(`underdominanceCoeff`). The genotype is given by two flags, `true` for a derived allele, in the
form of the genotype-fitness matrices of diploid viability selection. Taking the page's
approximate genotype fitnesses as these exact values is introduced here.

Source: as defined on the repository page *Alpha model of the effect-size–frequency relationship*
(`alpha-model-of-the-effect-size-frequency-relationship.md` in
`alpha-model-of-frequency-dependent-effect-sizes` under
`graph/roadmap/Biology/quantitative-genetics/covariance-between-relatives`), which credits
[E. M. Koch and S. R. Sunyaev, *Maintenance of complex trait variation: classic theory and modern
data* (Eq. (1), Figures 1–2 and the section on alpha models)][koch2021maintenance]
(not read; unverified). -/
noncomputable def underdominantFitness (P : Params) (β x : ℝ) (b c : Bool) : ℝ :=
  1 + underdominanceCoeff P β * ((if b then 1 else 0) + (if c then 1 else 0) - 2 * x) ^ 2

end Domains.Biology.StatisticalGenetics.EffectSizeAlphaModel
