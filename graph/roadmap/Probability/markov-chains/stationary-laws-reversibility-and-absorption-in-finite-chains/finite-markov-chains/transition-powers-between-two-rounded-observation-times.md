# Transition powers between two rounded observation times

Let $E$ be a nonempty finite set and let $P_N$ be stochastic matrices on
$E$. Suppose $h_N>0$, $h_N\to0$ and $(P_N-I)/h_N\to Q$ entrywise.
For every pair of real times $0\le s\le t$,

$$
P_N^{\lfloor t/h_N\rfloor-\lfloor s/h_N\rfloor}
\longrightarrow \exp((t-s)Q)
$$

entrywise, with the zeroth power equal to the identity. The exponent
counts the grid steps after $s$ up to and including $t$.

## Depends on

- [Stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Matrix powers of a stochastic matrix](../kolmogorov-s-criterion-for-reversibility/mat-pow.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Transition semigroup of a continuous-time Markov chain](../../finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Maximum of a nonempty finite set](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md)
- [Cauchy criterion for convergence on the real line](../../../../Analysis/sequences-and-series/limits-of-real-sequences/cauchy-convergence.md)
- [Pairwise distances on sufficiently late tails](../../../../Topology/metric-spaces/the-metric-cauchy-criterion/pairwise-distances-on-sufficiently-late-tails.md)
- [Limit of a finite sum](../../../../Topology/topological-groups/limit-of-a-finite-sum.md)
- [Continuity of the ring operations in the order topology](../../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [Compound-interest limit for the exponential in a Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md): use the maximum absolute row sum as the matrix norm.

## Expansion

Control the difference of the two rounding errors. The exponent need
not equal the integer part of the elapsed time divided by the mesh.

## Sources

Derived from the compound-interest limit with a varying exponent.
