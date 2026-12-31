# Shifting the exposed-case count by one

Consider one table under the fixed-margin conditional law, with integer
total $T\ge2$, case count $N$ and exposed count $M$ in $\{0,\ldots,T\}$,
and odds ratio $\psi>0$. Write $A$ for the exposed-case count and put
$B=N-A$, $C=M-A$, $D=T-N-M+A$. For every function $g:\mathbb Z\to\mathbb R$,

$$
\mathbb E[AD\,g(A)]=\psi\,\mathbb E[BC\,g(A+1)].
$$

Only values of $g$ on the feasible counts matter: $AD$ vanishes at the
lower endpoint and $BC$ at the upper endpoint. The identity includes a
one-point support.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Conditional law of the exposed-case count](conditional-law.md): the relative weights are $h(T,M,N,a)\psi^a$.
- [Hypergeometric mass function](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real.md): expand the two binomial coefficients in each weight.
- [A product identity for adjacent binomial coefficients](../../../../Combinatorics/binomial-coefficients/a-product-identity-for-adjacent-binomial-coefficients.md): apply the identity to $(M,a)$ and $(T-M,N-a-1)$ for adjacent feasible counts $a,a+1$.
- [Change of variables formula for expected values](../../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): evaluate each expectation under the law of $A$.
- [Expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum.md): sum over the finite support.
- [Reindexing a finite sum by a bijection](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): match each feasible count below the maximum with its successor.
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): factor out the common $\psi$.

## Expansion

Formalize the index shift after dropping the vanishing boundary terms,
without dividing by a cell count.

## Sources

Derived from the fixed-margin mass function and the adjacent binomial identity.
