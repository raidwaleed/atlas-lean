# Faithful conjugation on the full matrix algebra

Let $K$ be a field and $d\ge 1$ an integer. Write $V=M_d(K)$ for the vector space of **all**
$d\times d$ matrices, $I_d$ for the identity matrix and $\mathrm{GL}_K(V)$ for the group of
invertible $K$-linear maps on $V$. The projective linear group $\mathrm{PGL}_d(K)$ is the
quotient of $\mathrm{GL}_d(K)$ by the nonzero scalar matrices.

Conjugation defines an injective homomorphism

$$
\operatorname{Ad}:\mathrm{PGL}_d(K)\longrightarrow\mathrm{GL}_K(V),\qquad
\operatorname{Ad}([A])(X)=AXA^{-1}.
$$

For every subgroup $H\le\mathrm{PGL}_d(K)$, the fixed subspace is the simultaneous commutant

$$
V^H=\{X\in V:XA=AX\text{ for all }A\in\mathrm{GL}_d(K)\text{ with }[A]\in H\}.
$$

It contains the line $K I_d$. In degree one the projective group is trivial and this line is all of $V$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Projective linear group](../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md), with both scalar homomorphisms the identity.
- [Group homomorphism](../../../semigroups-and-monoids/group-homomorphism.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Fixed submodule of a representation](../../../../RepresentationTheory/representations-of-groups/invariant-vectors-of-a-representation/the-common-fixed-submodule.md)

## Proof depends on

- [Conjugation by units of a monoid](../../../permutation-groups/group-actions/equivariant-maps-and-induced-actions/conjugation-by-units-of-a-monoid/multiplicative-conjugation.md)
- [Inducing a homomorphism on a quotient group](../../../group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [Center of the general linear group](general-linear-center.md), for $d\ge 2$.
- [Faithfulness by the identity kernel criterion](../../../permutation-groups/group-actions/monoid-actions-and-restrictions/faithfulness-by-the-identity-kernel-criterion/identity-kernel.md)

## Sources

- The argument for the faithful action and its fixed subspace is ours. For the projective quotient and invariants, see the Mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Matrix.ProjGenLinGroup` and `Representation.invariants`.
- P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, Proposition 2.3.5, pp. 58–59 (not read; unverified), for the scalar center.
