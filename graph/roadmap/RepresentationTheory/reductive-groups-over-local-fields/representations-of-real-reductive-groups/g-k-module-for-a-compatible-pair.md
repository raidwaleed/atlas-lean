# (g, K)-modules for a Harish-Chandra pair

Let $K$ be a compact connected Lie group with Lie algebra $\mathfrak{k}$. Let $\mathfrak{g}$ be a finite-dimensional
real Lie algebra containing $\mathfrak{k}$ as a Lie subalgebra. Suppose that the adjoint action of $\mathfrak{k}$ on
$\mathfrak{g}$ integrates to an action $\operatorname{Ad}$ of $K$ on $\mathfrak{g}$: its differential sends $Y \in \mathfrak{k}$ to
$X \mapsto [Y,X]$. Then $(\mathfrak{g}, K)$ is a **Harish-Chandra pair**.

A **$(\mathfrak{g}, K)$-module** for this pair is a complex vector space $V$ with a real Lie algebra homomorphism
$\pi \colon \mathfrak{g} \to \operatorname{End}_{\mathbb{C}}(V)$ and a representation $\rho$ of $K$ by complex-linear maps
such that:

1. As a $K$-module, $V$ is an algebraic direct sum of finite-dimensional continuous representations of $K$.
2. For each $Y \in \mathfrak{k}$, the operator $d\rho(Y)$ obtained by differentiating on the summands equals $\pi(Y)$.

## Remarks

The source's claims beyond the statement above. For connected $K$, equivariance follows from the definition;
it is not a further axiom (Etingof, Exercise 5.8). For $k \in K$ and $X \in \mathfrak{g}$,

$$
\rho(k)\pi(X) = \pi(\operatorname{Ad}(k)X)\rho(k).
$$

## Expansion

Separate pages are needed for Harish-Chandra pairs, smoothness of finite-dimensional continuous representations
of a compact Lie group and the differentiated action on an algebraic direct sum of such representations.

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Lie algebra structure on the tangent space at the identity](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/lie-algebra-structure-at-the-identity.md), for $\operatorname{Lie}(K)$
- [Representation of a Lie algebra](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra-representation.md), for $\pi$
- [A module and its monoid action](../../representations-of-groups/bundled-linear-representations-of-a-monoid/a-module-and-its-monoid-action.md), for the linear action of $K$
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md), for the differentiated action on smooth vectors

## Proof depends on

None.

## Sources

- P. Etingof, *Representations of Lie groups*, lecture notes, arXiv:2401.01446v3 (2026), §5.2, p. 31
  (Harish-Chandra pairs and Definition 5.7(i)), and Exercise 5.8, p. 32 (equivariance).
