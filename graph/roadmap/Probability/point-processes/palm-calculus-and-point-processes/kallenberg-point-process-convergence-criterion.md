# Kallenberg's convergence criterion for point processes

Convergence of void probabilities together with convergence of mean counts suffices for weak convergence of point processes to a simple limit.

**Theorem (Kallenberg).** Let $\mathbb X$ be a locally compact second-countable Hausdorff space, let $N_1,N_2,\dots$ be point processes on $\mathbb X$ and $N$ a simple point process on $\mathbb X$, and let $\mathcal U$ be a dissecting ring of relatively compact Borel sets $U$ with $N(\partial U)=0$ almost surely. Suppose that for every $U\in\mathcal U$,

$$\lim_{n\to\infty}\Pr(N_n(U)=0)=\Pr(N(U)=0),\qquad\limsup_{n\to\infty}\mathbb E N_n(U)\le\mathbb E N(U)<\infty .$$

Then $N_n$ converges in distribution to $N$ in the vague topology.

## Proof sketch

The sequence is tight, because the mean counts are eventually bounded on relatively compact sets. The mean measure of a subsequential limit is at most that of $N$, so the limit almost surely does not charge the boundaries of the ring's sets, and it has the same void probabilities on the ring as $N$. By [Rényi's theorem](renyi-dissecting-ring.md), the limit with its multiplicities removed then has the law of $N$, and the bound on the mean counts shows that no multiplicity was removed.

## Expansion

The vague topology on locally finite point measures; countable separating families and covers
from a dissecting ring; tightness under local mean bounds; continuity of counts at measures
that do not charge the boundary; mean bounds and almost surely null ring boundaries for
subsequential limits.

## Depends on

- [Second-countable topological space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Counting measure of a finite tuple of points](../poisson-point-processes/counting-measure.md)
- [Measurability of a random measure by evaluation](measurability-by-evaluation.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Weak convergence of probability measures by real test functions](weak-convergence-by-real-tests.md)

## Proof depends on

- [Portmanteau: convergence on sets with null boundary](portmanteau-null-boundary.md)
- [Expected point counts with capped multiplicities](expected-capped-multiplicities.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Rényi’s theorem for void tests on a dissecting ring](renyi-dissecting-ring.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- O. Kallenberg, Characterization and convergence of random measures and point processes, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 27 (1973), 9-21, <https://doi.org/10.1007/BF00736004>.
- O. Kallenberg, Random Measures, Theory and Applications, Springer (2017), Chapter 4, <https://doi.org/10.1007/978-3-319-41598-7>.
