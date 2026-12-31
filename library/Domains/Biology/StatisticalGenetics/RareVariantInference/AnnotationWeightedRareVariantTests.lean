/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Annotation-weighted burden, SKAT and ACAT-V statistics

For a set of rare variants, the STAAR framework estimates the probability that each variant is
causal from a functional annotation and uses it as an extra weight in three variant-set
statistics: the burden statistic, the SKAT statistic and the ACAT-V statistic. The variant
weights are the Beta densities of the minor allele frequencies, and the statistics are built from
the marginal scores of the variants under the null model.

## Main definitions

* `quantitativeCausalProbability`, `qualitativeCausalProbability`: the estimated causal
  probabilities $\hat\pi_{jk}$ from a quantitative or a qualitative annotation.
* `marginalScore`: the marginal score $S_j$ of a variant.
* `burdenStatistic`, `skatStatistic`, `acatVStatistic`: the annotation-weighted statistics.

## Conventions

* Subjects form a finite type `S`, the variants of the set a finite type `ι`, and all sequenced
  variants a finite type `V`.
* The fitted means of the null model, the minor allele frequencies and counts, and the p-values
  are data.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.AnnotationWeightedRareVariantTests

/-- **Causal probability from a quantitative annotation.** For a quantitative annotation with
values $A_x$ across all $M$ sequenced variants $x$, the estimated probability that a variant $j$
is causal is

$$\hat\pi_{jk} = \frac{\operatorname{rank}(A_{jk})}{M},$$

the rank of its annotation value among the $M$ values, divided by $M$. The intercept annotation
$k = 0$ has $\hat\pi_{j0} = 1$.

The rank of a value is read as the number of variants whose annotation value is at most it, so
that tied values share the largest of their ranks; this reading is introduced here. At least one
sequenced variant, $M > 0$, which the quotient needs and the page leaves implicit, is kept as a
hypothesis that the formula does not use.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
noncomputable def quantitativeCausalProbability {V : Type*} [Fintype V] (A : V → ℝ)
    (_hM : 0 < Fintype.card V) (x : V) : ℝ :=
  ((univ.filter fun y => A y ≤ A x).card : ℝ) / Fintype.card V

/-- **Causal probability from a qualitative annotation.** For a qualitative annotation coded
$A_x = 1$ for the variants $x$ in the functional group $F$ and $A_x = 0$ otherwise, the estimated
probability that a variant $j$ is causal is $\hat\pi_{jk} = A_{jk}$: $1$ in $F$ and $0$ outside.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
noncomputable def qualitativeCausalProbability {V : Type*} (F : Set V) (x : V) : ℝ :=
  F.indicator 1 x

/-- **Marginal score.** For subjects $i$ with traits $Y_i$, genotypes $G_{ij}$ of the variants $j$
of the set and fitted means $\hat\mu_i$ under the null model $\beta = 0$, the marginal score of
variant $j$ is

$$S_j = \sum_i G_{ij} (Y_i - \hat\mu_i).$$

The null model, $g(\mu_i) = \alpha_0 + X_i^\top \alpha$ with an additional random effect for
related samples, is not formalized: its fitted means are data.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
def marginalScore {S ι : Type*} [Fintype S] (G : S → ι → ℝ) (Y μhat : S → ℝ) (j : ι) : ℝ :=
  ∑ i, G i j * (Y i - μhat i)

/-- **Annotation-weighted burden statistic.** For a set of variants $j$ with minor allele
frequencies $\mathrm{MAF}_j$, weights $w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2)$, the density
of the Beta distribution with parameters $a_1$ and $a_2$ (`ProbabilityTheory.betaPDFReal`),
estimated causal probabilities $\hat\pi_{jk}$ for an annotation $k$
(`quantitativeCausalProbability`, `qualitativeCausalProbability`, or $1$ for the intercept) and
marginal scores $S_j$ (`marginalScore`), the annotation-$k$ burden statistic is

$$Q_{\mathrm{Burden},k} = \Big(\sum_j \hat\pi_{jk} w_j S_j\Big)^2.$$

The causal probabilities of the variants of the set are a parameter, which covers every kind of
annotation. Positive parameters $a_1, a_2 > 0$ and frequencies $0 < \mathrm{MAF}_j < 1$, which the
Beta density needs and the page leaves implicit, are kept as hypotheses that the formula does not
use.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
noncomputable def burdenStatistic {S ι : Type*} [Fintype S] [Fintype ι] (a₁ a₂ : ℝ)
    (_ha : 0 < a₁ ∧ 0 < a₂) (maf : ι → ℝ) (_hmaf : ∀ j, 0 < maf j ∧ maf j < 1)
    (pihat : ι → ℝ) (G : S → ι → ℝ) (Y μhat : S → ℝ) : ℝ :=
  (∑ j, pihat j * betaPDFReal a₁ a₂ (maf j) * marginalScore G Y μhat j) ^ 2

/-- **Annotation-weighted SKAT statistic.** With the frequencies $\mathrm{MAF}_j$, Beta weights
$w_j$, causal probabilities $\hat\pi_{jk}$ and marginal scores $S_j$ of `burdenStatistic`, the
annotation-$k$ SKAT statistic is

$$Q_{\mathrm{SKAT},k} = \sum_j \hat\pi_{jk} w_j^2 S_j^2.$$

The causal probabilities are a parameter and the hypotheses on $a_1$, $a_2$ and the frequencies
are those of `burdenStatistic`.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
noncomputable def skatStatistic {S ι : Type*} [Fintype S] [Fintype ι] (a₁ a₂ : ℝ)
    (_ha : 0 < a₁ ∧ 0 < a₂) (maf : ι → ℝ) (_hmaf : ∀ j, 0 < maf j ∧ maf j < 1)
    (pihat : ι → ℝ) (G : S → ι → ℝ) (Y μhat : S → ℝ) : ℝ :=
  ∑ j, pihat j * betaPDFReal a₁ a₂ (maf j) ^ 2 * marginalScore G Y μhat j ^ 2

/-- **Annotation-weighted ACAT-V statistic.** For a set of variants $j$ with minor allele
frequencies $\mathrm{MAF}_j$, minor allele counts $\mathrm{MAC}_j$, Beta weights $w_j$ and causal
probabilities $\hat\pi_{jk}$ as in `burdenStatistic`, single-variant p-values $p_j$ of the scores
$S_j$, and the annotation-$k$ burden p-value $p_{0,k}$ of the variants with
$\mathrm{MAC}_j \le 10$, the annotation-$k$ ACAT-V statistic is

$$Q_{\mathrm{ACAT\text{-}V},k} = \overline{c}\, \tan\big((0.5 - p_{0,k})\pi\big) +
  \sum_{j : \mathrm{MAC}_j > 10} c_j \tan\big((0.5 - p_j)\pi\big),$$

where $c_j = \hat\pi_{jk} w_j^2 \mathrm{MAF}_j(1 - \mathrm{MAF}_j)$ and $\overline{c}$ is the
average of $c_j$ over the variants with $\mathrm{MAC}_j \le 10$, of which the set must contain at
least one.

The frequencies, counts and p-values are data: how the p-values are computed is not formalized.
The hypotheses on $a_1$, $a_2$ and the frequencies are those of `burdenStatistic`. p-values
strictly between $0$ and $1$, for which the tangents are finite and which the page leaves
implicit, are kept as hypotheses that the formula does not use.

Source: as defined on the repository page *Annotation-weighted burden, SKAT and ACAT-V statistics*
(`annotation-weighted-burden-skat-and-acat-v-statistics.md` in
`staar-annotation-weighted-rare-variant-tests` under
`rare-variant-admixture-family-and-liability-tests` in `bayesian-rare-variant-detection` under
`graph/roadmap/Biology/statistical-genetics/association-tests`), which credits [X. Li, Z. Li,
H. Zhou et al., *Dynamic incorporation of multiple in silico functional annotations empowers rare
variant association analysis of large whole-genome sequencing studies at scale*
(Online Methods)][li2020dynamic] (not read; unverified). -/
noncomputable def acatVStatistic {ι : Type*} [Fintype ι] (a₁ a₂ : ℝ) (_ha : 0 < a₁ ∧ 0 < a₂)
    (maf : ι → ℝ) (_hmaf : ∀ j, 0 < maf j ∧ maf j < 1) (pihat : ι → ℝ) (mac : ι → ℕ)
    (_hrare : (univ.filter fun j => mac j ≤ 10).Nonempty) (p : ι → ℝ)
    (_hp : ∀ j, 10 < mac j → 0 < p j ∧ p j < 1) (p₀ : ℝ) (_hp₀ : 0 < p₀ ∧ p₀ < 1) : ℝ :=
  let c : ι → ℝ := fun j => pihat j * betaPDFReal a₁ a₂ (maf j) ^ 2 * (maf j * (1 - maf j))
  (∑ j ∈ univ.filter (fun j => mac j ≤ 10), c j) / (univ.filter fun j => mac j ≤ 10).card *
      Real.tan ((1 / 2 - p₀) * Real.pi) +
    ∑ j ∈ univ.filter (fun j => 10 < mac j), c j * Real.tan ((1 / 2 - p j) * Real.pi)

end Domains.Biology.StatisticalGenetics.AnnotationWeightedRareVariantTests
