# Four lines and the projective image of a complex lift

Put $u=\sqrt{-2}$, $A=\mathbb Z[u]$ and $G=\mathrm{GL}_2(\mathbb F_3)$. Let $\Psi:G\to\mathrm{GL}_2(A)$ be any group homomorphism whose reduction under $u\mapsto-1$ is the identity on $G$. For any unital ring homomorphism $\iota:A\to\mathbb C$ the entrywise composite $P=\iota\circ\Psi$ is a faithful irreducible representation of $G$ on $\mathbb C^2$. Its linear image is solvable of order $48$. Its projective image is isomorphic to the permutation group of the four lines in $\mathbb F_3^2$, hence to $S_4$.

## Depends on

- [A section of reduction for two-by-two matrices over the field of three elements](explicit-section-of-reduction-modulo-three.md), for the reduction convention only; no condition on the image in a particular matrix monoid is needed.
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md), here the field of three elements.
- [Irreducible complex matrix representation](../../../../RepresentationTheory/lie-and-topological-representations/groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Solvable group](../../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Projective space of a vector space](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md), here the lines through zero in a plane.
- The projective image is the image modulo invertible scalar matrices, using the [quotient group](../../../../GroupTheory/group-basics/quotient-group.md).

## Proof depends on

- [Determinant and scalars of a mod-three section](determinant-and-scalars-of-a-mod-three-section.md)
- [Center of the general linear group and its action on lines](../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/general-linear-center.md)
- [The permutation homomorphism of an action](../../../../GroupTheory/permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Cardinality of the projective line modulo an integer](../../../../GroupTheory/abelian-groups/cyclic-subgroups-z-mod-square/card-projective-line-zmod.md), at modulus three.
- [Number of permutations](../../../../Combinatorics/permutations/card-perm.md)
- [Order of $\mathrm{PGL}_2$ over a finite field](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/card-proj-gen-lin-group-fin-two.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)
- [Symmetric groups on at most four points are solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/solvability-of-symmetric-and-alternating-groups/symmetric-groups-on-at-most-four-points-are-solvable.md)
- [An extension of solvable groups is solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/an-extension-of-solvable-groups-is-solvable.md)
- [Maschke's theorem](../../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)

## Expansion

Check that the projective kernel is exactly the scalar pair, not just that it contains that pair. Identify the quotient by the action on lines and compare orders. If there were an invariant complex line, complete reducibility would force an abelian linear image, which cannot have this permutation quotient.

## Sources

- The statement and argument are derived here.
