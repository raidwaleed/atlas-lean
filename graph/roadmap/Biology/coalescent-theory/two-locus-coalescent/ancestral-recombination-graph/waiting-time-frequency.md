# Allele frequency from coalescence waiting times

At a biallelic locus with a single mutation, follow the marginal coalescent
tree backward from the present. Between the present and the mutation, treat
the chromosomes carrying the focal allele and those carrying the other
allele as two subpopulations. Label them $1$ and $0$, respectively.

For each $a\in\{0,1\}$, start a time interval with $n_a$ lineages of that
type. Let $Y_a>0$ be the elapsed generations up to the $\ell_a$-th
coalescence among them, where $1\le\ell_a<n_a$. Model the haploid size of
that subpopulation as constant over the interval and estimate it there by

$$
\widehat N_a=\frac{Y_a}{2\left(1/(n_a-\ell_a)-1/n_a\right)}.
$$

The intervals and numbers of events may differ between the two types. At a
time $t$ in the past with size estimates for both types, the **waiting-time
estimator** of the focal frequency is

$$
\widehat p(t)=\frac{\widehat N_1(t)}{\widehat N_1(t)+\widehat N_0(t)}.
$$

Edge and Coop use one coalescence at a time, the classic skyline estimate.
Once a type has coalesced to one lineage, they carry its last size estimate
backward. For the ancestral allele they keep that value; for the derived
allele they set the size to zero from the midpoint of its mutation branch
back into the past.

## Depends on

- [Genome ARGs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [Local trees with node times](../tree-sequence-encoding-represents-local-trees-ex.md)
- [Classic skyline estimate of population size](../../skyline-plot-estimates-of-population-size/skyline-estimate.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), pp. 238–239, Fig. 2B, Eqs. (6)–(11) and the implementation conventions following Eqs. (10) and (11).
