# The eGRM as a conditional expectation under Poisson mutation

Hold the ancestral recombination graph $\mathcal G$ fixed, including the
pairing of sample tips into diploid individuals. Place mutations by an
infinite-sites Poisson process on its branches: each mutation gives a new
site, and branch $b$ has intensity $w_b=\mu\ell_b t_b$, with common rate
$\mu>0$, genomic span $\ell_b$ and duration $t_b$. Use the segregating
branches and single-site matrices $G_b$ of the [branch average](branch-egrm.md),
with $\sum_b w_b>0$.

Write $M$ for the number of mutations and $b_s$ for the branch hit at site
$s$. The genotype GRM averages the standardized genotype products over sites.
Its conditional expectation is the eGRM:

$$
\mathbb E\!\left[\frac{1}{M}\sum_{s=1}^{M}G_{b_s}
  \,\middle|\, \mathcal G,\ M>0\right]
= \frac{\sum_b w_b G_b}{\sum_b w_b}.
$$

The expectation is entrywise, over mutation placements. The condition $M>0$
makes explicit the domain of the site average in Eq. (1) of Link et al.; no
matrix is assigned to an empty set of variants here.

## Depends on

- [Expected genetic relatedness from branches](branch-egrm.md)
- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [Independent Poisson counts on disjoint sets](../../../../Probability/point-processes/poisson-point-processes/map-apply-pi.md)
- [Sums of independent Poisson counts](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure-of-nonempty.md)
- [Conditional law of a Poisson count given the total](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/exact-conditional-tests-for-poisson-rates/has-law-cond-binomial-library-fraction.md)
- [Mean of a binomial law](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/lintegral-nat-cast-binomial.md)

## Sources

- V. Link et al., [*Tree-based QTL mapping with expected local genetic relatedness matrices*](https://edgepopgen.github.io/edgelab/pdf/Link_Schraiber_etal_AJHG_2023.pdf), American Journal of Human Genetics 110 (2023), pp. 2078–2079, Fig. 1B and the discussion of the conditional expectation and branch weights following Eq. (1).
