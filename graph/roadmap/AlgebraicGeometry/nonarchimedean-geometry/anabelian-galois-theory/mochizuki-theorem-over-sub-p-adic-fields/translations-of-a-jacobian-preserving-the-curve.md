# No nonzero translation of the Jacobian maps a curve of genus at least two to itself

Let $C$ be a smooth connected complex projective curve of genus $g \ge 2$, $J(C)$ its Jacobian, $P$ a point of $C$ and
$\iota_P \colon C \to J(C)$ the [Abel–Jacobi map](../../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/exists-unique-of-curve-comp.md)
based at $P$.

**Theorem.** If $a \in J(C)$ and $a + \iota_P(C) = \iota_P(C)$, then $a = 0$.

For $g = 1$ the statement fails: $\iota_P$ is then an isomorphism $C \cong J(C)$, and every translation maps its image to itself.

## Depends on

- [Universal property of the Jacobian](../../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/exists-unique-of-curve-comp.md), for the Jacobian and the Abel–Jacobi map

## Proof depends on

- [Torelli theorem for smooth projective curves](../../../hodge-theory/variations-of-hodge-structure/torelli-theorem-for-curves.md),
  its uniqueness clause for $g \ge 2$: an automorphism $\sigma$ of $C$ with $\sigma_* = \mathrm{id}$ on $J(C)$ is the identity

## Expansion

A good expansion adds a page for the Abel–Jacobi map of a curve of positive genus being a closed immersion, used to write the translation as an
automorphism of $C$.

## Sources

- The statement in this form and its proof are derived here. It is the step that the first paragraph of the proof of Theorem 14.1 of
  Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), 319–423, uses for curves of genus at least $2$ (not read; unverified).
