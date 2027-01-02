# Linear one-step scheme on a Banach space

Let $\mathcal B$ be a real or complex Banach space and let $k_0 > 0$. A linear scheme on $\mathcal B$ is a family of bounded linear operators $S_k : \mathcal B \to \mathcal B$ indexed by the time steps $k \in (0, k_0]$. It is used in the form $v^{n+1} = S_k v^n$, so that $v^n = S_k^n v^0$ for every integer $n \ge 0$.

See [consistency](consistency-of-a-linear-scheme.md), [consistency of order p](consistency-of-order-p-of-a-linear-scheme.md), [convergence](convergence-of-a-linear-scheme.md) and [stability](lax-richtmyer-consistency-stability-and-convergence.md) for the notions of the Lax–Richtmyer theory.

## Remarks

- A spatial mesh does not appear in the definition: it is taken to be a fixed function of $k$.
- Implicit schemes are included when each step defines a bounded operator.
- Multistep schemes are included after they are rewritten as one-step schemes for vectors of consecutive levels, when the resulting steps are bounded operators.

These remarks are not part of the definition.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the scheme (4.2.2)–(4.2.3) with the mesh a function of $k$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
