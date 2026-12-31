# The nodal polynomial of an indexed family

Let $R$ be a commutative ring with identity, $I$ an index set, $S$ a finite subset of $I$ and $x:I\to R$ a family of nodes. Its **nodal polynomial** on $S$ is

$$
N_S(X)=\prod_{j\in S}(X-x_j)\in R[X],\qquad x_j=x(j).
$$

Equal values at different indices contribute separate factors. For $S=\varnothing$ the product is $1$.

## Sources

- Mathlib, [`Lagrange.nodal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L537-L538).
