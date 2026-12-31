# Bounded commutants and intertwiners of irreducible unitary representations

Let $G$ be a locally compact Hausdorff group. Let $\pi$ on $H$ and
$\rho$ on $K$ be strongly continuous unitary representations of $G$ on
nonzero complex Hilbert spaces. Assume that each is irreducible: its
only closed invariant subspaces are zero and the whole space. Neither
space need be separable or finite dimensional.

Every bounded linear operator $A:H\to H$ satisfying
$A\pi(g)=\pi(g)A$ for all $g\in G$ is $zI_H$ for some $z\in\mathbb C$.
More generally, if a bounded linear map $T:H\to K$ satisfies

$$
T\pi(g)=\rho(g)T\qquad(g\in G),
$$

then $T=0$ or $T$ is a positive real multiple of a unitary intertwiner
from $H$ onto $K$. In particular, $T=0$ if the representations are not
unitarily equivalent.

## Depends on

- [Unitary representations of locally compact groups](unitary-representations-and-representations-of-compact-groups.md)

## Proof depends on

- [Adjoint of a bounded operator](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), also on a [finite Hilbert sum](../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md).
- [Multiplication form of the bounded self-adjoint spectral theorem](../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)
- [Closed subspaces and orthogonal projections](../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof sketch

A bounded operator $A$ commuting with $\pi(G)$ has self-adjoint parts
$(A+A^*)/2$ and $(A-A^*)/2i$, each commuting with $\pi(G)$ as $\pi$ is
unitary. If a self-adjoint
operator commutes with $\pi(G)$, so do its spectral projections, which
are then $0$ or $1$ by irreducibility, and the operator is a scalar. For
an intertwiner $T$, $T^*T$ and $TT^*$ are therefore scalars, and a
nonzero $T$ is a positive multiple of a unitary equivalence.

## Expansion

An invariant linear subspace need not be closed. The spectral
projections of the two self-adjoint parts are considered separately,
without a commutation hypothesis between those parts.

## Sources

The bounded intertwiner result is derived here. The references concern
the setting of the orthogonality relations, not this proof.

- A. L. Carey, [*Square-integrable representations of non-unimodular groups*](https://doi.org/10.1017/S0004972700036728), Bull. Austral. Math. Soc. 15 (1976), 1–12, §1 (not read; unverified).
- A. I. Shtern, [*Integrable representation*](http://encyclopediaofmath.org/index.php?title=Integrable_representation&oldid=51797), *Encyclopedia of Mathematics*, revision 51797, orthogonality relations for unimodular groups (not read; unverified).
