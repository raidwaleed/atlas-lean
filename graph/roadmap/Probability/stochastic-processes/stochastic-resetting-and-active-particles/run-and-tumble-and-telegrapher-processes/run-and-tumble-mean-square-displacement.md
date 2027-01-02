# Mean-square displacement of the run-and-tumble process

Let $(X_t)_{t\ge0}$ be a one-dimensional run-and-tumble process with speed $v>0$, reversal rate $\gamma>0$ and initial position $x_0\in\mathbb R$. For every $t\ge0$,

$$
\mathbb E\bigl[(X_t-x_0)^2\bigr]=\frac{v^2}{2\gamma^2}\bigl(2\gamma t-1+e^{-2\gamma t}\bigr).
$$

The formula does not depend on the law of the initial orientation.

## Depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)

## Proof depends on

- [Orientation autocorrelation of the run-and-tumble process](run-and-tumble-orientation-autocorrelation.md): integrate $v^2e^{-2\gamma|r-s|}$ over $(r,s)\in[0,t]^2$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): it exchanges the expectation and the two time integrals.

## Sources

- K. Malakar, V. Jemseena, A. Kundu, K. Vijay Kumar, S. Sabhapandit, S. N. Majumdar, S. Redner, and A. Dhar, *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 2, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
