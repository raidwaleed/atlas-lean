# Borel's fixed point theorem over an algebraically closed field

Let $k$ be an algebraically closed field of any characteristic. Let $G$ be a smooth connected affine group scheme of finite type over $k$ whose group of points $G(k)$ is [solvable](../../../../GroupTheory/soluble-finite-groups/solvable-group.md). Let $X$ be a nonempty complete [variety](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md) over $k$, that is, a variety whose structure morphism to $\operatorname{Spec} k$ is proper; it need not be irreducible or smooth. Let $G \times_k X \to X$ be an action of $G$ on $X$ over $k$.

Then there is a point $x \in X(k)$ with $g x = x$ for all $g \in G(k)$.

## Expansion

The proof is by induction on the dimension of $G$; if it is $0$, then $G$ is trivial. Otherwise let $D$ be the Zariski closure of the commutator subgroup of $G(k)$, with its reduced structure. It is a connected normal solvable subgroup of smaller dimension, so by induction the closed set $Y$ of the fixed points of $D$ in $X$ is not empty, and it is stable under $G$. An orbit of $G$ of least dimension in $Y$ is closed, so it is complete. Let $H$ be the stabilizer of a point $y$ of this orbit as a subgroup scheme of $G$. It contains $D$, so it is normal, and $G/H$ is a connected affine algebraic group. The map $g \mapsto g y$ from $G$ to the orbit, with its reduced structure, is faithfully flat, by generic flatness and translation. So $G/H$ is isomorphic to the orbit, and it is complete. A connected variety that is complete and affine is a point, so $H = G$ and $y$ is a fixed point. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Borel's book for the fixed point theorem, compare the statement and the assumptions on the group and on the variety with it and give the place.

## Depends on

- [Group schemes over a base](../../../abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Is Smooth](../../../abelian-varieties/flatness-and-etaleness-criteria-steps/is-smooth.md), for smooth group schemes
- [Is Finite Type Over Field](../../../abelian-varieties/flatness-and-etaleness-criteria-steps/is-finite-type-over-field.md)
- [Solvable group](../../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Geometrically reduced variety over a field](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Proper morphisms of schemes](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md)

## Proof depends on

- [Derived length of a solvable group](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/derived-length.md)
- [Quotient of a group variety by a closed normal subgroup scheme](../../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-of-a-group-variety-by-a-normal-subgroup-scheme.md), for the existence of $G/H$; that $G/H$ is affine is a further fact

## Sources

- A. Borel, *Linear Algebraic Groups*, second enlarged edition, Graduate Texts in Mathematics 126, Springer, 1991 (not read; unverified).
- J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975 (not read; unverified).
