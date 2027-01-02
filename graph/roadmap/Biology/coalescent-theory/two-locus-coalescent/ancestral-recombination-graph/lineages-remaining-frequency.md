# Allele frequency from lineages remaining at grid times

Fix a dated marginal tree at a biallelic locus with one mutation. From the
present back to the mutation, consider the focal allele ($a=1$) and the
other allele ($a=0$) separately. Over an interval of $\Delta t>0$
generations on a prescribed time grid, model each type's haploid population
size as constant. Let $n_a$ and $r_a$ be its ancestral lineage counts at the
more recent and more ancient ends, respectively.

For $n_a>r_a>1$, define

$$
d_a=\log\frac{r_a}{r_a-1}-\log\frac{n_a}{n_a-1},
\qquad \widehat N_a=\frac{\Delta t}{2d_a}.
$$

The **lineages-remaining estimator** of focal frequency is the ratio
$\widehat N_1/(\widehat N_1+\widehat N_0)$ wherever the two size estimates
are available and their sum is positive. When both counts decrease to more
than one on the same interval, the interval length cancels:

$$
\widehat p=\frac{\widehat N_1}{\widehat N_1+\widehat N_0}
=\frac{d_0}{d_0+d_1}.
$$

Edge and Coop use the following conventions for the size estimates before
taking the ratio:

- If $n_a>1$ and $r_a=n_a$, extend the interval to the next grid point by
  which a coalescence of that type has occurred, using the extended duration.
- If $n_a>1$ and $r_a=1$, use $2(1-1/n_a)$ as the elapsed coalescent time
  in place of $2d_a$.
- Once a type has one lineage, carry the last size estimate further into the
  past. Keep it constant for the ancestral allele. For the derived allele,
  change it to zero at the midpoint of the branch bearing the mutation.

## Depends on

- [Genome ARGs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [Local trees with node times](../tree-sequence-encoding-represents-local-trees-ex.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), pp. 238–240, Fig. 2C, Eqs. (6)–(7) and (12)–(14); Appendix C, final subsection on edge cases for the lineages-remaining estimator.
