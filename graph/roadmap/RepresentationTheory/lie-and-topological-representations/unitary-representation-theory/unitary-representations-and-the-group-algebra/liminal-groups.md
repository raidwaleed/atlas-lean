# Liminal locally compact groups

Let $G$ be a locally compact Hausdorff [topological group](../../../../Topology/topological-groups/topological-group.md) with a regular left [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $dx$. Inner products are taken to be linear in the first argument. A unitary representation $\pi$ of $G$ on a complex Hilbert space $H$ is a homomorphism from $G$ to the group of unitary operators on $H$ such that $x \mapsto \pi(x)v$ is continuous for every $v \in H$. It is irreducible if $H \ne 0$ and $0$ and $H$ are the only closed subspaces of $H$ that all operators $\pi(x)$ map into themselves. For an integrable function $f : G \to \mathbb{C}$ let $\pi(f)$ be the bounded operator on $H$ with

$$\langle \pi(f) v, w \rangle = \int_G f(x) \, \langle \pi(x) v, w \rangle \, dx \qquad \text{for all } v, w \in H.$$

The group $G$ is *liminal* if, for every irreducible unitary representation $\pi$ of $G$ and every $f \in L^1(G)$, the operator $\pi(f)$ is compact, that is, it maps the unit ball of $H$ to a set with compact closure.

The definition does not depend on the choice of the regular left Haar measure, because another choice multiplies every operator $\pi(f)$ by the same positive number.

## Expansion

- Source-check: look in Dixmier's book for the definition of a liminal locally compact group and of a liminal star algebra, compare the definition, which is stated there for a C*-algebra or for the group algebra, with this one and give the place.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Unitary representations and star representations of the group algebra](unitary-and-star-representations.md), for the operators $\pi(f)$

## Proof depends on

None.

## Related topics

- [Postliminal nonunital C*-algebra](../../../../Analysis/operator-algebras/representations-and-states/postliminal/is-postliminal.md)
- [Irreducible unitary representations of a compact group are finite dimensional](../../representations-of-compact-groups/finite-dimensionality-of-irreducible-unitary-representations.md)

## Sources

- J. Dixmier, *C\*-Algebras*, North-Holland, 1977 (not read; unverified).
