# Orientation autocorrelation of the run-and-tumble process

Let $(\sigma_t)_{t\ge0}$ be the orientation of a one-dimensional run-and-tumble motion with reversal rate $\gamma>0$. For all $s,t\ge0$,

$$
\mathbb E[\sigma_s\sigma_t]=e^{-2\gamma|t-s|}.
$$

The formula does not depend on the law of the initial orientation.

## Depends on

- [Orientation of a one-dimensional run-and-tumble motion](run-and-tumble-orientation.md)

## Proof depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md): for $s\le t$, almost surely $\sigma_s\sigma_t=(-1)^{N_t-N_s}$, where $N_t-N_s$ has the Poisson law of mean $\gamma(t-s)$.
- [Generating function of the Poisson distribution](../../../../Biology/population-genetics/haldane-s-survival-probability-of-a-beneficial-m/pgf-poisson-measure.md): evaluate it at $-1$.

## Sources

- K. Malakar, V. Jemseena, A. Kundu, K. Vijay Kumar, S. Sabhapandit, S. N. Majumdar, S. Redner, and A. Dhar, *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 2, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
