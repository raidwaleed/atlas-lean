# Exact-data convergence of Landweber iteration in real Hilbert spaces

Let $A\colon X\to Y$ be an injective bounded linear operator between real Hilbert spaces. Suppose that $\|A\|\le 1$ and that the range of $A$ is dense in $Y$. Write $A^*$ for the adjoint of $A$ and $I_X$ for the identity on $X$.

For any $x^\dagger\in X$, take exact data $y^\dagger=Ax^\dagger$. The Landweber iterates starting at zero with unit step converge in norm to $x^\dagger$:

$$R_k y^\dagger=\sum_{j=0}^{k-1}(I_X-A^*A)^j A^*y^\dagger \longrightarrow x^\dagger \qquad (k\to\infty).$$

Here $k$ ranges over the nonnegative integers and the sum at $k=0$ is zero.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Finite geometric sum multiplied by one minus the ratio](../../../../../Algebra/big-operators/finite-geometric-sums/finite-geometric-sum-times-one-minus-the-ratio.md)
- [The double orthogonal complement is the closure](../../../../hilbert-spaces/hilbert-projection-theorem/the-double-orthogonal-complement-is-the-closure.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Scalar decay bound for the Landweber residual polynomial](landweber-scalar-decay-bound.md)
- [Uniform boundedness principle](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md), for the exact-data maps $R_k A$ on $X$.

## Related results

- [Landweber iteration as a spectral filter and exact-data convergence](../ill-posed-equations-and-spectral-regularization/landweber-iteration-filter-and-exact-convergence.md): the complex case, with a relaxation parameter.

## Sources

- Bangti Jin, *Computational Inverse Problems*, Chinese University of Hong Kong, autumn 2024, Lecture 6 (4 October 2024), slides 19–21.
