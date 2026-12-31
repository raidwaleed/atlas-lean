# Linear stochastic approximation with Markov eligibility traces

Let $(i_t)_{t\ge0}$ be a Markov chain on a finite nonempty set $S$ with arbitrary
initial law, irreducible aperiodic transition matrix $P$ and stationary distribution
$\pi$. Take $d\ge0$, a trace decay $0\le q<1$, and functions
$f:S\to\mathbb R^d$, $h:S\times S\to\mathbb R^d$ and $c:S\times S\to\mathbb R$.
Use the [trace](forgetting-the-past-in-a-finite-markov-trace-observation.md) $z_t=\sum_{k=0}^t q^k f(i_{t-k})$.
Let $F$ have rows $f(i)^\top$, and let $U$ have rows
$\sum_j P_{ij}[h(i,j)^\top, c(i,j)]$. With $I$ the identity on $\mathbb R^S$, split
the limiting mean into its first $d$ columns and its last column:

$$
[A,b]=F^\top\operatorname{diag}(\pi)(I-qP)^{-1}U.
$$

Suppose $v^\top A v<0$ for every nonzero $v\in\mathbb R^d$. Symmetry is not required.
Let $(\alpha_t)_{t\ge0}$ be deterministic positive real numbers with
$\sum_t\alpha_t=\infty$ and $\sum_t\alpha_t^2<\infty$. Starting at any
$x_0\in\mathbb R^d$, set

$$
x_{t+1}=x_t+\alpha_t z_t\bigl(h(i_t,i_{t+1})^\top x_t+c(i_t,i_{t+1})\bigr).
$$

Then $Ax+b=0$ has a unique solution and $x_t$ converges to it almost surely.
No monotonicity of the steps or prior bound on the iterates is assumed.
For $d=0$ there is only the zero vector.

## Expansion

The probabilistic step is simultaneous control of weighted coefficient sums on
successive blocks of prescribed total step size. The deterministic step compares
one block to the affine mean recursion, with an error estimate that allows the
starting norm of the block to be arbitrarily large. Both steps have pages of their own,
listed first under Proof depends on; combining them over blocks of smaller and smaller
total step size needs no further page.

## Depends on

- [Finite-state Markov chain](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Trace and limiting mean matrix](forgetting-the-past-in-a-finite-markov-trace-observation.md)

## Proof depends on

- [Block sums of centred trace products tend to zero almost surely](block-sums-of-centred-trace-products-vanish.md), for the probabilistic step
- [One block of a perturbed affine recursion with a negative definite mean](one-block-of-a-perturbed-affine-recursion.md), for the deterministic step
- [Bounded trace and limiting mean matrix](forgetting-the-past-in-a-finite-markov-trace-observation.md)

## Sources

- Derived here for the trace convention of the [finite Markov trace observation](forgetting-the-past-in-a-finite-markov-trace-observation.md).
