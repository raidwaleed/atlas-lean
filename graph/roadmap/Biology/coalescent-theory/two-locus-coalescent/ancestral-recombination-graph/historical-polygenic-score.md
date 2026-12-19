# Historical mean polygenic score from marginal trees

Fix $k$ biallelic loci for a diploid population. At locus $i$, assign the
focal allele a known additive effect $\beta_i\in\mathbb R$ per copy and the
other allele effect zero. If the focal allele has population frequency
$p_i(t)$ at time $t$ before the present, the population mean polygenic score
at that time is

$$
Z(t)=2\sum_{i=1}^k\beta_i p_i(t).
$$

Choose the proportion-of-lineages, waiting-time or lineages-remaining
method. Apply it to the dated marginal tree at each locus to obtain the
historical frequency estimate $\widehat p_i(t)$. At each time for which all
these estimates are defined, the **reconstructed score** is

$$
\widehat Z(t)=2\sum_{i=1}^k\beta_i\widehat p_i(t).
$$

The factor two counts the two copies of each locus in a diploid individual.

## Depends on

- [Ancestral mean genetic value](../../../population-genetics/neutral-drift-of-population-genetic-values/ancestral-mean.md)
- [Allele frequency from the proportion of ancestral lineages](proportion-of-lineages.md)
- [Allele frequency from coalescence waiting times](waiting-time-frequency.md)
- [Allele frequency from lineages remaining at grid times](lineages-remaining-frequency.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), pp. 236–238, Eqs. (1)–(2) and Fig. 2.
