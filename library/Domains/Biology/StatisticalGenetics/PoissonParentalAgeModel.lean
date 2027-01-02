/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
public import Mathlib.Data.PNat.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson parental-age model of de novo mutations

In a parent–offspring trio, the number of de novo mutations a child inherits on the background
of one parent is Poisson, with a mean linear in that parent's age at conception: the parent's age
at the child's birth minus the gestation time. The intercepts and age effects of the two parents
are the parental-age effects of
`Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios.ParentalAgeEffects`, with the
paternal and maternal means `paternalMean` and `maternalMean` at an age at conception. The module
defines the laws of the paternal and maternal counts (`paternalCountLaw`, `maternalCountLaw`), the
per-base-pair, per-generation mutation rates on each background (`paternalMutationRate`,
`maternalMutationRate`) and in total (`generationMutationRate`), and the male-to-female mutation
ratio (`maleToFemaleRatio`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Biology.StatisticalGenetics.PoissonParentalAgeModel

open Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios

/-- **Poisson parental-age model, paternal background.** For parental-age effects of de novo
mutations with paternal intercept $\beta^{\mathrm m}_0$ (the mean at age zero at conception) and
paternal age effect $\beta^{\mathrm m}_1$ per year, a gestation time $C$ and a father aged
$B^{\mathrm m}$ at the child's birth, the law of the number $Y^{\mathrm m}$ of de novo mutations
the child inherits on the paternal background: Poisson with mean
$\beta^{\mathrm m}_0 + \beta^{\mathrm m}_1 (B^{\mathrm m} - C)$, the paternal mean at the father's
age $B^{\mathrm m} - C$ at conception. A Poisson mean is nonnegative, so the definition takes the
nonnegativity of this mean as a hypothesis. Here $\beta^{\mathrm m}_0$ and $\beta^{\mathrm m}_1$ are
the paternal intercept and slope of the parental-age effects (`e.paternalIntercept` and
`e.paternalSlope`), and, following the page, the superscript $\mathrm m$ marks the male parent, as
$\mathrm f$ marks the female one.

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def paternalCountLaw (e : ParentalAgeEffects) (C Bm : ℝ)
    (h : 0 ≤ paternalMean e (Bm - C)) : Measure ℕ :=
  poissonMeasure ⟨paternalMean e (Bm - C), h⟩

/-- **Poisson parental-age model, maternal background.** For parental-age effects of de novo
mutations with maternal intercept $\beta^{\mathrm f}_0$ (the mean at age zero at conception) and
maternal age effect $\beta^{\mathrm f}_1$ per year, a gestation time $C$ and a mother aged
$B^{\mathrm f}$ at the child's birth, the law of the number $Y^{\mathrm f}$ of de novo mutations
the child inherits on the maternal background: Poisson with mean
$\beta^{\mathrm f}_0 + \beta^{\mathrm f}_1 (B^{\mathrm f} - C)$, the maternal mean at the mother's
age $B^{\mathrm f} - C$ at conception. A Poisson mean is nonnegative, so the definition takes the
nonnegativity of this mean as a hypothesis. Here $\beta^{\mathrm f}_0$ and $\beta^{\mathrm f}_1$ are
the maternal intercept and slope of the parental-age effects (`e.maternalIntercept` and
`e.maternalSlope`).

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def maternalCountLaw (e : ParentalAgeEffects) (C Bf : ℝ)
    (h : 0 ≤ maternalMean e (Bf - C)) : Measure ℕ :=
  poissonMeasure ⟨maternalMean e (Bf - C), h⟩

/-- **Paternal per-generation mutation rate.** For parental-age effects of de novo mutations and
a haploid autosomal genome size of $H$ base pairs, the per-base-pair, per-generation mutation rate
on the paternal background when the father is aged $G^{\mathrm m}$ at conception:
$\mu^{\mathrm m}(G^{\mathrm m}) = (\beta^{\mathrm m}_0 + \beta^{\mathrm m}_1 G^{\mathrm m}) / (2H)$,
the paternal mean at that age divided by $2H$. On the page the paternal mean at that age is the
mean of a Poisson count, hence nonnegative; the formula does not use this hypothesis. Taking $H$ as
a positive whole number is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def paternalMutationRate (e : ParentalAgeEffects) (H : ℕ+) (Gm : ℝ)
    (_h : 0 ≤ paternalMean e Gm) : ℝ :=
  paternalMean e Gm / (2 * ((H : ℕ) : ℝ))

/-- **Maternal per-generation mutation rate.** For parental-age effects of de novo mutations and
a haploid autosomal genome size of $H$ base pairs, the per-base-pair, per-generation mutation rate
on the maternal background when the mother is aged $G^{\mathrm f}$ at conception:
$\mu^{\mathrm f}(G^{\mathrm f}) = (\beta^{\mathrm f}_0 + \beta^{\mathrm f}_1 G^{\mathrm f}) / (2H)$,
the maternal mean at that age divided by $2H$. On the page the maternal mean at that age is the
mean of a Poisson count, hence nonnegative; the formula does not use this hypothesis. Taking $H$ as
a positive whole number is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def maternalMutationRate (e : ParentalAgeEffects) (H : ℕ+) (Gf : ℝ)
    (_h : 0 ≤ maternalMean e Gf) : ℝ :=
  maternalMean e Gf / (2 * ((H : ℕ) : ℝ))

/-- **Per-generation mutation rate.** For parental-age effects of de novo mutations, a haploid
autosomal genome size of $H$ base pairs, and a father aged $G^{\mathrm m}$ and a mother aged
$G^{\mathrm f}$ at conception, the per-base-pair, per-generation mutation rate
$\mu_g = \mu^{\mathrm m}(G^{\mathrm m}) + \mu^{\mathrm f}(G^{\mathrm f})$, the sum of the paternal
and maternal per-generation mutation rates at those ages; equivalently, the parental-age effects'
expected count per generation at those ages (`expectedCount`) divided by $2H$. On the page the
paternal and maternal means at those ages are means of Poisson counts, hence nonnegative; the
formula does not use these hypotheses. Taking $H$ as a positive whole number is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def generationMutationRate (e : ParentalAgeEffects) (H : ℕ+) (Gm Gf : ℝ)
    (hm : 0 ≤ paternalMean e Gm) (hf : 0 ≤ maternalMean e Gf) : ℝ :=
  paternalMutationRate e H Gm hm + maternalMutationRate e H Gf hf

/-- **Male-to-female mutation ratio.** For parental-age effects of de novo mutations, and a father
aged $G^{\mathrm m}$ and a mother aged $G^{\mathrm f}$ at conception, the ratio
$\alpha = (\beta^{\mathrm m}_0 + \beta^{\mathrm m}_1 G^{\mathrm m}) /
(\beta^{\mathrm f}_0 + \beta^{\mathrm f}_1 G^{\mathrm f})$ of the paternal mean at the father's
age to the maternal mean at the mother's age. As the page takes the Poisson means
$\beta_0 + \beta_1 (B - C)$ positive, the mother's age is one at which the maternal mean is
positive, so that the ratio is defined. On the page the paternal mean at the father's age is the
mean of a Poisson count, hence nonnegative; the formula does not use this hypothesis.

Source: as defined on the repository page `graph/roadmap/Biology/molecular-evolution/`
`origination-fixation-dynamics/germline-de-novo-mutation-rates/`
`de-novo-mutation-rate-estimation-from-pedigrees/`
`poisson-parental-age-model-of-de-novo-mutations.md`,
which credits [F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and
M. Przeworski, *A comparison of humans and baboons suggests germline mutation rates do not track
cell divisions* (Methods *Calculating per-generation mutation rates and age effects* and
*Testing age effects and intercepts*)][wu2020comparison] (not read; unverified). -/
noncomputable def maleToFemaleRatio (e : ParentalAgeEffects) (Gm : ℝ)
    (_hm : 0 ≤ paternalMean e Gm) (Gf : {G : ℝ // 0 < maternalMean e G}) : ℝ :=
  paternalMean e Gm / maternalMean e Gf

end Domains.Biology.StatisticalGenetics.PoissonParentalAgeModel
