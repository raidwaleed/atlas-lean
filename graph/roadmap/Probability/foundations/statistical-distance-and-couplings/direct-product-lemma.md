# Direct product lemma for statistical distance

Let $\mu, \nu$ be probability measures on a measurable space, and let $\delta = \delta(\mu, \nu)$ be their [total variation distance](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), also called statistical distance: the supremum of $|\mu(B) - \nu(B)|$ over all measurable sets $B$. For every natural number $k$, the laws $\mu^{\otimes k}$ and $\nu^{\otimes k}$ of $k$ independent samples satisfy

$$
1 - 2\exp\Big(-\frac{k\delta^2}{2}\Big) \le \delta\big(\mu^{\otimes k}, \nu^{\otimes k}\big) \le k\,\delta.
$$

For $k = 0$ the two bounds are $-1$ and $0$.

## Proof sketch

Argument given here; not taken from the source. The upper bound is the hybrid bound for products. For the lower bound, the case $k=0$ is immediate. Otherwise let $S$ be a positive Hahn set for the signed measure $\mu-\nu$, so $\mu(S) - \nu(S) = \delta$, and distinguish by counting coordinates in $S$ against the midpoint threshold $k(\mu(S) + \nu(S))/2$. Hoeffding's inequality bounds the probability of a wrong decision under either distribution by $e^{-k\delta^2/2}$, so this test has advantage at least $1 - 2e^{-k\delta^2/2}$.

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003, Lemma 3.4, pp. 209–210 (discrete distributions). The version for every measurable space is derived here, with a Hahn set and Hoeffding's inequality.
- W. Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", Journal of the American Statistical Association 58(301), 1963.
