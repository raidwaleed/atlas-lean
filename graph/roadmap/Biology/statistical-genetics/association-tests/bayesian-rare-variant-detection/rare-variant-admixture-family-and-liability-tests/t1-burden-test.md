# T1 burden test

A case-control sample with at least one case and at least one control is sequenced over a gene, and each individual is assigned to one ancestry stratum. Fix in advance a class of qualifying variants (for example the nonsynonymous, the deleterious-predicted or the disruptive ones) and a real-valued function $S(c_1, c_0)$ of two counts, for instance the difference of the proportions of carriers among cases and among controls.

**Collapsing.** Keep the qualifying variants whose minor allele has frequency below $1\%$ in the whole sample. An individual is a carrier if it has a minor allele of at least one of the variants kept. Let $c_1$ and $c_0$ be the numbers of carriers among the cases and among the controls.

**Significance.** Let $\Pi$ be the finite group of the permutations of the individuals that map each ancestry stratum to itself. For $\pi \in \Pi$ let $c_1^\pi$ and $c_0^\pi$ be the two counts after the case and control labels have been permuted by $\pi$, with the genotypes left in place. The T1 burden test is the test with the [permutation p-value](../../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/permutation-pvalue.md)

$$p = \frac{\#\{\pi \in \Pi : S(c_1^\pi, c_0^\pi) \ge S(c_1, c_0)\}}{|\Pi|}.$$

The set of variants kept does not depend on the labels, so it is the same for every permutation.

## Depends on

- [Permutation p-value](../../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/permutation-pvalue.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Power calculations for the T1 test must account for the fact that oversampling cases and sampling noise can push some causal alleles with population frequency below $1\%$ above the sample-frequency cutoff.

See [Carrier frequencies of rare alleles among cases and controls](carrier-frequencies-of-rare-alleles-among-cases-and-controls.md) for the proportions that a liability threshold model predicts.

## Sources

- R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et al., "Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial infarction", Nature (2015), Methods "Rare Variant Association Analysis" and "Sample Size Extrapolations and Power Calculations for Burden of Rare Variants", <https://doi.org/10.1038/nature13917>, PMCID PMC4319990.
