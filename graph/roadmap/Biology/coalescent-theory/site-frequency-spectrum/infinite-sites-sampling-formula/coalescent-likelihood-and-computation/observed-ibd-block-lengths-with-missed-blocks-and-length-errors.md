# Observed IBD block lengths with missed blocks and length errors

Consider a pair of haploid genomes over a region of genetic length $\gamma > 0$ Morgans, and let $\mu$ be the law of the time $t > 0$, in generations, to their most recent common
ancestor at a fixed site, with a finite mean $\int t\, \mu(dt)$. If the ends of chromosomes are neglected, the expected number of blocks shared identical by descent with a length in $[u, v]$, in Morgans, is
$\int_u^v n_\mu(\ell)\, d\ell$ with the **true block density**, whose integral over all lengths is $2 \gamma \int t\, \mu(dt) < \infty$,

$$
n_\mu(\ell) = \gamma \int_{(0, \infty)} (2t)^2 e^{-2 t \ell}\, \mu(dt) \qquad (\ell > 0) .
$$

This is $\gamma$ times the density of the length of the block that covers a fixed site, divided by the length, for the law of that length on
[Expected IBD sharing from coalescence times and Erlang segment lengths](../../../structured-coalescent/ibd-sharing-under-migration/expected-ibd-sharing-from-coalescence-times-and-erlang-segment-lengths.md).

Detection is described by three functions: $c(\ell) \in [0, 1]$, the probability that a block of length $\ell$ is detected; $r(\ell, y) \ge 0$ with $\int_0^\infty r(\ell, y)\, dy = 1$, the
density of the reported length $y$ of a detected block of length $\ell$; and an integrable $b(y) \ge 0$, the density of the falsely reported blocks. All are measurable. The **observed block density** is

$$
m_\mu(y) = b(y) + \int_0^\infty n_\mu(\ell)\, c(\ell)\, r(\ell, y)\, d\ell .
$$

For disjoint length bins $B_1, \dots, B_k$, the numbers $N_1, \dots, N_k$ of reported blocks in the bins are modelled as independent Poisson variables with the means $\int_{B_i} m_\mu(y)\, dy$. The inverse problem is to
estimate $\mu$ from $N_1, \dots, N_k$.

## Depends on

- [Expected IBD sharing from coalescence times and Erlang segment lengths](../../../structured-coalescent/ibd-sharing-under-migration/expected-ibd-sharing-from-coalescence-times-and-erlang-segment-lengths.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Ralph and Coop model detection by a length-dependent probability of missing a block and an exponential law for the error in the length, with the
functions on [Fitted detection probability and length error for IBD blocks](fitted-detection-probability-and-length-error-for-ibd-blocks.md). They treat the recovery of the ancestry times from
block counts as an ill-conditioned inverse problem and add a penalty to the negative log-likelihood (Equation (10)).

On a chromosome with ends, the measure on [Expected IBD block lengths on a chromosome of finite length](expected-ibd-block-lengths-on-a-chromosome-of-finite-length.md) takes the place of
$n_\mu(\ell)\, d\ell$ (Ralph and Coop, Equations (5)–(7)). To neglect the ends means to drop the atom of that measure and the blocks that touch one end, to
replace the factor $\gamma - \ell$ in its density by $\gamma$, and to let $\ell$ run over $(0, \infty)$. This gives $n_\mu$, as an approximation for blocks much shorter than the chromosome
(Ringbauer, Coop and Barton, Equations (4) and (5)).

## Sources

- P. Ralph and G. Coop, The geography of recent genetic ancestry across Europe, PLoS Biol. 11 (2013), e1001555, Materials and Methods, *Inferring Ages of Common Ancestors*, Equations (4)–(10),
  for the model on a chromosome with ends and for the remarks. <https://doi.org/10.1371/journal.pbio.1001555> (PMC3646727)
- H. Ringbauer, G. Coop and N. H. Barton, Inferring recent demography from isolation by distance of long shared sequence blocks, Genetics 205 (2017), 1335–1351, Equations (2)–(5) for the true
  block density, *Poisson model* with Equation (11) for the counts in bins, and Appendix D, Equation (D1), for the observed block density, there on a chromosome with ends. <https://doi.org/10.1534/genetics.116.196220> (PMC5340342)
