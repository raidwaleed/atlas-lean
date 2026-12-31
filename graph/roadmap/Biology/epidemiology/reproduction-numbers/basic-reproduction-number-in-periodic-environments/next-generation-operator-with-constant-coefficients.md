# The next-generation operator with constant coefficients

Let $n\ge1$ and $T>0$, let $F$ be a real $n\times n$ matrix with nonnegative entries and $V$ a real $n\times n$ matrix with nonpositive off-diagonal entries such that $e^{-TV}$ has spectral radius less than $1$. Let $C_T$ be the Banach space of continuous $T$-periodic functions $\varphi:\mathbb R\to\mathbb C^n$ with the maximum norm, and

$$
(L\varphi)(t)=\int_0^\infty e^{-aV}F\varphi(t-a)\,da .
$$

Then $V$ is invertible, $V^{-1}$ has nonnegative entries, $L$ is a bounded linear operator on $C_T$, and its spectral radius is

$$
\rho(L)=\rho(FV^{-1}),
$$

the [reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md).

## Depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Metzler matrices generate nonnegative semigroups](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md)
- [Uniform exponential decay of a periodic linear system with all multipliers inside the unit disc](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/uniform-exponential-decay-from-multipliers-inside-the-unit-disc.md), for a constant coefficient matrix
- [Spectral radius formula in a complex Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md), for $L$ and for $V^{-1}F$
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the continuity of $L\varphi$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
