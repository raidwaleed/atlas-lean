# One-dimensional G-Brownian motion

Let $(\Omega, \mathcal{H}, \mathbb{E})$ be a [sublinear expectation space](../sublinear-expectation-spaces/sublinear-expectation-space.md). A family $(B_t)_{t \ge 0}$ of elements of $\mathcal{H}$ is called a *one-dimensional G-Brownian motion* on this space when

1. $B_0 = 0$;
2. $B_1$ is [G-normally distributed](../g-normal-distribution/is-gnormal.md);
3. for all $s, t \ge 0$, the increment $B_{t+s} - B_t$ is [identically distributed](../sublinear-expectation-spaces/ident-distrib.md) with $\sqrt{s}\, B_1$;
4. for all $s, t \ge 0$, all integers $n \ge 1$ and all $0 \le t_1 \le \dots \le t_n \le t$, the increment $B_{t+s} - B_t$ is [independent from](../sublinear-expectation-spaces/indep-from.md) the vector $(B_{t_1}, \dots, B_{t_n})$.

The numbers $\overline{\sigma}^2 = \mathbb{E}[B_1^2]$ and $\underline{\sigma}^2 = -\mathbb{E}[-B_1^2]$ are called the *upper variance* and the *lower variance* of $B$.

## Remarks

See [Itô integral against a one-dimensional G-Brownian motion](ito-integral-against-g-brownian-motion.md) for integrals $\int_0^T \eta_t\,dB_t$, and [Quadratic variation increments of a one-dimensional G-Brownian motion](quadratic-variation-increments-of-g-brownian-motion.md) for sums of squares of increments.

## Expansion

- Source-check: look in Peng's lecture notes for the definition of G-Brownian motion, compare the four conditions with it and give the place.

## Depends on

- [Sublinear expectation space](../sublinear-expectation-spaces/sublinear-expectation-space.md)
- [Identically distributed random vectors](../sublinear-expectation-spaces/ident-distrib.md)
- [Independence under a sublinear expectation](../sublinear-expectation-spaces/indep-from.md)
- [G-normal distribution, one-dimensional](../g-normal-distribution/is-gnormal.md)

## Proof depends on

None.

## Sources

- S. Peng, *Nonlinear Expectations and Stochastic Calculus under Uncertainty*, arXiv:1002.4546v1, 2010 (not read; unverified).
