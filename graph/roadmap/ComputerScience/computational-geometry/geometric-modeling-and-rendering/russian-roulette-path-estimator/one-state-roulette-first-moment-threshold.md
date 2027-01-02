# First-moment threshold for one-state roulette

Take the [roulette visit sum](roulette-mean-for-signed-emissions.md) on one
state with $P=E=1$, transport $T=t\ge 0$, and stopping probability $0<q<1$.
Allow all $t$, including $t\ge 1$. With $N$ the number of moves, the score is
$Z=\sum_{k=0}^N (t/(1-q))^k$, with initial term $1$ even for $t=0$.

In the extended nonnegative reals, the mean equals the target series
$\mathbb E Z=\sum_{k=0}^{\infty}t^k$, so

$$
\mathbb E Z < \infty \iff t < 1.
$$

At the boundary $t=1$ with $q=1/2$, the chain terminates almost surely, yet the
target series and the expected score both diverge.

## Depends on

- [Termination of finite-state roulette](finite-state-roulette-termination.md)
- [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

See the [roulette references](README.md#sources) for the stopping and weight
conventions. The first-moment threshold and boundary example are derived here.
