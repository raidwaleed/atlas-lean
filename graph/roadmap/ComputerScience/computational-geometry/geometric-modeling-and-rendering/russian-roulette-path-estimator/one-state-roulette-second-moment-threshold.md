# Second-moment threshold for one-state roulette

Take the [roulette visit sum](roulette-mean-for-signed-emissions.md) on one
state with $P=E=1$, transport $T=t\ge 0$, and stopping probability $0<q<1$.
Allow all $t$, including $t\ge 1$. With $N$ the number of moves, the score is
$Z=\sum_{k=0}^N (t/(1-q))^k$, with initial term $1$ even for $t=0$.

In the extended nonnegative reals, the second moment satisfies the sharp
threshold

$$
\mathbb E[Z^2] < \infty \iff t^2 < 1-q.
$$

Because $0<q<1$, the condition $t^2<1-q$ implies $t<1$. At $t=1/2$ and $q=4/5$,
the target series and mean equal $2$, yet $t^2=1/4>1/5=1-q$ and
$\mathbb E[Z^2]=\infty$.

## Depends on

- [Termination of finite-state roulette](finite-state-roulette-termination.md)
- [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [First-moment threshold for one-state roulette](one-state-roulette-first-moment-threshold.md)
- [Finite variance of the roulette visit sum](finite-variance-of-the-roulette-visit-sum.md)
- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

See the [roulette references](README.md#sources) for the stopping and weight
conventions. The second-moment threshold and boundary example are derived here.
