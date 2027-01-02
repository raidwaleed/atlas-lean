# An interior maximum of a tilted squared distance forces positive Gaussian curvature

Let $\Sigma\subset\mathbb R^3$ be a smooth embedded surface and let $p$ be an interior point of $\Sigma$. Let $c\in\mathbb R^3$, let $n$ be a unit vector, let $\varepsilon>0$, and put

$$
F(x)=\langle x-c,n\rangle+\varepsilon\,|x-c|^2\qquad(x\in\mathbb R^3).
$$

If the restriction of $F$ to $\Sigma$ has a local maximum at $p$ and $\langle p-c,n\rangle\ge 0$, then the Gaussian curvature of $\Sigma$ at $p$ satisfies $K(p)>0$. More precisely, $\lambda=|\nabla F(p)|$ is at least $1$, the vector $\nu=\nabla F(p)/\lambda$ is a unit normal of $\Sigma$ at $p$, and both principal curvatures of $\Sigma$ at $p$ for the normal $\nu$ are at most $-2\varepsilon/\lambda$, so $K(p)\ge 4\varepsilon^2/\lambda^2$.

## Depends on

- [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md)

## Proof depends on

- [Regular level sets are locally graphs](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md), for writing the surface near $p$ as a graph over its tangent plane
- [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md), for the principal curvatures as eigenvalues of the Hessian of that graph
- [Fermat's theorem in normed spaces](../../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md), for the normal direction of $\nabla F(p)$ at the maximum
- [Second-derivative test, necessary condition](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/is-local-min-hessian-quadratic-nonneg.md), applied to minus $F$ along the surface, for the sign of the Hessian

## Expansion

The proof, by expanding $F$ along the graph of the surface over its tangent plane at $p$, is in the pull-request description.

## Sources

- The argument is derived here.
