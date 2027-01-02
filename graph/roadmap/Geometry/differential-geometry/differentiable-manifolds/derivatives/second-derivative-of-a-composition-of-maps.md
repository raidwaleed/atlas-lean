# Second derivative of a composition of maps between manifolds with affine connections

Let $M$, $N$ and $P$ be finite-dimensional smooth real manifolds without boundary, each with a smooth affine connection. Let $f\colon M \to N$ and $g\colon N \to P$ be maps of class $C^2$. Write $\nabla df$, $\nabla dg$ and $\nabla d(g \circ f)$ for the [second derivatives](second-derivative-of-a-map-between-manifolds-with-connections.md) of the three maps with respect to the given connections; the same connection of $N$ is used for $f$ and for $g$. Then, for every $p \in M$ and all $u, v \in T_pM$,

$$\nabla d(g \circ f)_p(u, v) = dg_{f(p)}\bigl( \nabla df_p(u, v) \bigr) + \nabla dg_{f(p)}\bigl( df_p(u), df_p(v) \bigr).$$

## Expansion

In charts, the chain rule for second partial derivatives gives a term with the second derivatives of $f$ and a term with the second derivatives of $g$. The terms with the coefficients of the connections of $M$ and of $P$ go to the first and to the second summand of the formula. The coefficients of the connection of $N$ enter both summands, with opposite signs, and cancel. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Eells and Sampson's article for the formula for the second fundamental form of a composition of maps between Riemannian manifolds, compare the statement with it and give the place. The statement here allows any smooth affine connections.

## Depends on

- [Second derivative of a map between manifolds with affine connections](second-derivative-of-a-map-between-manifolds-with-connections.md)
- [The derivative of a map at a point](derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)

## Proof depends on

- [Chain rule for the derivative](derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)

## Sources

- J. Eells and J. H. Sampson, "Harmonic mappings of Riemannian manifolds", *American Journal of Mathematics* 86 (1964), 109–160 (not read; unverified).
