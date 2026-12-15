# Geometric sum representation of the M/G/1 waiting time

Consider a stationary M/G/1 queue with Poisson arrival rate $\lambda>0$, unlimited waiting space and one work-conserving server serving in arrival order without interruption. Service times are independent copies of $B\ge 0$, independent of arrivals, with $0<b=E[B]<\infty$ and $\rho=\lambda b<1$. Write $W$ for a typical arriving customer's time until service begins.

Let $R_1,R_2,\ldots$ be independent copies of the equilibrium residual time with density $\Pr(B>t)/b$ for $t\ge 0$ and zero elsewhere. Independently of this sequence take an integer $K$ with $\Pr(K=k)=(1-\rho)\rho^k$ for $k=0,1,\ldots$. Then

$$
W\ \stackrel{d}{=}\ \sum_{j=1}^{K} R_j.
$$

This is equality in distribution, with the sum equal to zero when $K=0$. The count is the number of failures before the first success with success probability $1-\rho$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Equilibrium residual service time](residual-service-time-seen-by-a-random-arrival.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [A geometric measure on the number of failures](../../distributions/discrete/the-geometric-law-counting-failures-before-succe/a-geometric-measure-on-the-number-of-failures.md): $K$ counts failures, whereas $K+1$ counts trials.
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)

## Proof depends on

- [Pollaczek–Khinchine transform of the M/G/1 waiting time](stationary-mg1-waiting-time-transform.md)
- [Moments from generating functions and Laplace–Stieltjes transforms](moments-from-generating-functions-and-laplace-stieltjes-transforms.md): the transform of a finite sum of independent variables
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md): no exponential moment is assumed
- [Laplace transform of an independent geometric sum](laplace-transform-of-an-independent-geometric-sum.md): take $r=\rho$ and summands with the equilibrium residual law.
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md): both laws are probability measures on the nonnegative half-line.
- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): express each transform as an integral against the corresponding law.
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): at index zero the two integrals both equal one.

## Expansion

Formalize the identification of the two laws using the transform at integer
arguments. Compare the input waiting-time transform with equation (7.17)
in the cited notes.

## Sources

The representation is derived here from the transform of $W$. The proof is in the commit message. The following reference is for the transform only.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.8, equation (7.17).
