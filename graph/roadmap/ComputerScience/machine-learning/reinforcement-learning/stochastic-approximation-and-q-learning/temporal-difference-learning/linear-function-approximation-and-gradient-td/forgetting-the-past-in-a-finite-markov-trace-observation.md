# Forgetting the past in a finite Markov trace observation

Let $(i_t)_{t\ge0}$ be a Markov chain on a nonempty finite set $S$ with
any initial law. Write $P$ for its transition matrix and $\pi$ for a
stationary probability vector. Assume $P$ is irreducible and aperiodic:
for each $i,j\in S$ some $n\ge1$ has $(P^n)_{ij}>0$, and for each $i$
the positive return times $n$ with $(P^n)_{ii}>0$ have greatest common
divisor one. Put $\mathcal F_s=\sigma(i_0,\ldots,i_s)$.

Fix integers $d,p\ge0$, functions $f:S\to\mathbb R^d$ and
$u:S\times S\to\mathbb R^p$, and $0\le q < 1$. For $t\ge0$ set

$$
z_t=\sum_{k=0}^t q^k f(i_{t-k}),\qquad Y_t=z_t u(i_t,i_{t+1})^\top.
$$

The term at $k=0$ has weight one even for $q=0$. Let $F$ and $U$ have
rows $f(i)^\top$ and $\sum_{j\in S}P_{ij}u(i,j)^\top$, respectively.
With $D=\operatorname{diag}(\pi)$ and $I$ the identity on $\mathbb R^S$, put

$$
M=F^\top D(I-qP)^{-1}U.
$$

There are a finite $C\ge0$ and $0 < \rho < 1$ depending only on
$P,\pi,q,f,u$ such that, for every initial law, almost surely for all
integers $0\le s\le t$,

$$
\bigl\|\mathbb E[Y_t\mid\mathcal F_s]-M\bigr\|_F\le C\rho^{t-s}.
$$

Expectation is entrywise and the squared Frobenius norm is the sum of
the squares of the entries, zero if $d=0$ or $p=0$. In particular,
$\lim_{t\to\infty}\mathbb E Y_t=M$ for the trace starting at time zero.

## Depends on

- [Finite-state Markov chain](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducibility](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Frobenius norm](../../../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md) for real matrices.

## Proof depends on

- [Finite chains satisfy the kernel Markov property](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Bridge between finite-chain encodings](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md), for powers of the transition kernel and matrix.
- [Conditional Chapman–Kolmogorov formula for bounded functions](../../../../../../Probability/markov-chains/chapman-kolmogorov-equations/cond-exp-comp-eq-integral-pow.md)
- [Tower property](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md) and [taking out a measurable factor](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Geometric convergence to stationarity](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md), after obtaining a common positive power from the return times.
- [Tail of a geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Neumann series with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Expansion

Separate primitivity of the transition matrix from the conditional mean
of a lagged product. Account for the tail of the finite trace as well as
the tail of the series defining the limiting mean.

## Sources

- Derived here. The trace generalizes the [on-policy prediction convention](README.md#on-policy-prediction).
