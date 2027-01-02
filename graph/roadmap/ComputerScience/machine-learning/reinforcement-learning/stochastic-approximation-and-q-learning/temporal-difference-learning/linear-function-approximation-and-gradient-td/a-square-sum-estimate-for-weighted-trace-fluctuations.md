# A square-sum estimate for weighted trace fluctuations

Use the [finite Markov trace observation](forgetting-the-past-in-a-finite-markov-trace-observation.md).
The chain $(i_t)_{t\ge0}$ on a nonempty finite set $S$ has arbitrary
initial law, irreducible aperiodic transition matrix $P$ and stationary
probability vector $\pi$. For integers $d,p\ge0$, functions
$f:S\to\mathbb R^d$, $u:S\times S\to\mathbb R^p$ and $0\le q < 1$, write

$$
Y_t=\left(\sum_{k=0}^t q^k f(i_{t-k})\right)u(i_t,i_{t+1})^\top,
\qquad M=F^\top\operatorname{diag}(\pi)(I-qP)^{-1}U.
$$

Here $q^0=1$, $I$ is the identity on $\mathbb R^S$, and the rows of $F,U$
are $f(i)^\top$ and $\sum_{j\in S}P_{ij}u(i,j)^\top$, respectively.

There is a finite $C'\ge0$ depending only on $P,\pi,q,f,u$ such that for
every initial law, every integer $N\ge0$ and all deterministic real
weights $w_0,\ldots,w_{N-1}$,

$$
\mathbb E\left\|\sum_{t=0}^{N-1}w_t(Y_t-M)\right\|_F^2
\le C'\sum_{t=0}^{N-1}w_t^2.
$$

The center is the same limiting mean $M$ even during the initial transient.
Both sums are empty for $N=0$. The squared Frobenius norm is the sum of
the squared entries, so the left side vanishes if $d=0$ or $p=0$.

## Depends on

- [Finite Markov trace observation](forgetting-the-past-in-a-finite-markov-trace-observation.md), for the chain, trace and limiting mean.
- [Frobenius norm](../../../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md)

## Proof depends on

- [Forgetting the past](forgetting-the-past-in-a-finite-markov-trace-observation.md), for the conditional estimate given the chain through the earlier observation's last transition.
- [Taking out a measurable factor](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md) and [preservation of integrals](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Cauchy–Schwarz inequality](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the Frobenius inner product.
- [Tail of a geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Expansion

The cross moment at $s < t$ involves a time gap of $t-s-1$, including
gap zero for consecutive observations. Separate this estimate from the
sum over pairs of times with signed weights.

## Sources

- Derived here for the trace convention generalizing the [on-policy prediction setup](README.md#on-policy-prediction).
