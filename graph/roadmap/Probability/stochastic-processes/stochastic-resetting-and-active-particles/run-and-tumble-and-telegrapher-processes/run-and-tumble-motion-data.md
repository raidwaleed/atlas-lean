# Data of a one-dimensional run-and-tumble motion

The data of a one-dimensional run-and-tumble motion on a probability space $(\Omega,P)$ are:

- a speed $v>0$, a reversal rate $\gamma>0$ and an initial position $x_0\in\mathbb R$, all three real constants;
- an initial orientation, a random variable $\varepsilon:\Omega\to\{-1,+1\}$;
- a [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md) $N=(N_t)_{t\ge0}$ of rate $\gamma$ under $P$, which counts the reversals and is independent of $\varepsilon$ as a whole path: $\varepsilon$ is independent of the family $(N_t)_{t\ge0}$.

See [Orientation of a one-dimensional run-and-tumble motion](run-and-tumble-orientation.md) for the direction at time $t$ and [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md) for the position.

## Remarks

The law of $\varepsilon$ is free. In particular $\varepsilon$ may be constant, and the two signs need not have the same probability. This is not part of the definition.

## Sources

- K. Malakar, V. Jemseena, A. Kundu, K. Vijay Kumar, S. Sabhapandit, S. N. Majumdar, S. Redner, and A. Dhar, *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 2, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
