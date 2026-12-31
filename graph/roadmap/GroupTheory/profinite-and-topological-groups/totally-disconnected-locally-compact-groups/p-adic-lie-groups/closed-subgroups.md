# Closed subgroups of a Lie group over the p-adic numbers

Let $p$ be a prime and let $G$ be a [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) of dimension $d \ge 0$ over $\mathbb{Q}_p$: a group that is also an analytic manifold modelled on $\mathbb{Q}_p^d$ and whose multiplication and inversion are analytic. Let $H$ be a subgroup of $G$ that is a closed subset of $G$.

Then $H$ is an analytic submanifold of $G$: there is an integer $r$ with $0 \le r \le d$ such that every $h \in H$ has an open neighbourhood $U$ in $G$ and an analytic chart $\psi$ of $G$, a bijection with analytic inverse from $U$ onto an open subset of $\mathbb{Q}_p^r \times \mathbb{Q}_p^{d - r}$, with

$$\psi(H \cap U) = \psi(U) \cap \bigl( \mathbb{Q}_p^r \times \{0\} \bigr).$$

With the charts that these $\psi$ induce on $H$, the group $H$ is a Lie group of dimension $r$ over $\mathbb{Q}_p$, and its topology is the subspace topology of $G$.

## Expansion

Let $\exp : \Lambda \to V$ be the exponential map of $G$ on a small lattice of the tangent space at the identity. Let $W$ be the subspace of the tangent space that is spanned by the vectors $X \in \Lambda$ with $\exp(X) \in H$, and choose among these vectors a basis $X_1, \dots, X_r$ of $W$. Since $H$ is closed and $\mathbb{Z}$ is dense in $\mathbb{Z}_p$, all the elements $\exp(t_i X_i)$ with $t_i \in \mathbb{Z}_p$ lie in $H$. Let $W'$ be a complement of $W$. Near the identity every element of $G$ is, in one way, a product $\exp(t_1 X_1) \cdots \exp(t_r X_r) \exp(Y)$ with small $t_i \in \mathbb{Z}_p$ and small $Y \in W'$, and this product gives an analytic chart, by the inverse function theorem for analytic maps over $\mathbb{Q}_p$. If the element is in $H$, then $\exp(Y) \in H$, so $Y \in W \cap W'$ and $Y = 0$. This gives the chart at the identity, and left translations by elements of $H$ carry it to the other points of $H$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Serre's lecture notes and in the third chapter of Bourbaki's book for the theorem on closed subgroups of a Lie group over the $p$-adic numbers, compare the statement and the notion of a submanifold with them and give the places.

## Depends on

- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Smooth manifolds and the order of differentiability](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Maximal atlas of a manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/maximal-atlas-of-a-manifold.md), for the analytic charts of $G$
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [A convergent local multilinear expansion](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md), for analytic maps

## Proof depends on

- [Exponential map and logarithm of a Lie group over the p-adic numbers](exponential-map-and-logarithm.md)
- [A Lie group is a topological group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/a-lie-group-is-a-topological-group.md)
- [Substitution preserves local analyticity](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md)

## Sources

- J.-P. Serre, *Lie Algebras and Lie Groups*, 2nd ed., Lecture Notes in Mathematics 1500, Springer, 1992 (not read; unverified).
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer, 1989 (not read; unverified).
