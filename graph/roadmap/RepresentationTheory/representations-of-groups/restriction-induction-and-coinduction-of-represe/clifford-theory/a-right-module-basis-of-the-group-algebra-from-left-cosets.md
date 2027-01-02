# A right module basis of the group algebra from left cosets

Let $k$ be a field, $G$ a group and $H\le G$. Choose one representative $t_c\in c$ for each left coset $c\in G/H$. Give $k[G]$ its right $k[H]$-module structure by multiplication through the subgroup inclusion. The map

$$
\bigoplus_{c\in G/H} k[H]\longrightarrow k[G],\qquad (a_c)_c\longmapsto\sum_c t_c a_c
$$

is an isomorphism of right $k[H]$-modules. Thus the $t_c$ form a right module basis. For $u=\sum_{g\in G}u_g g$, the coefficient of $h\in H$ in the $c$-component of the inverse is $u_{t_c h}$. No finiteness or normality assumption is made.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Monoid algebra and group algebra](../../representations-as-modules-over-monoid-algebras/monoid-algebra.md)
- [Transversal of the left cosets](../../../group-cohomology/corestriction/transversal.md), without requiring the representative of $H$ to be the identity.
- [Right module by restriction of scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-along-associative-ring-homomorphisms/right-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), with coefficients on the right, or equivalently with the opposite ring acting on the left.
- [The external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/statement.md)
- [Module over a semiring](../../../../Algebra/modules/module.md), using the opposite ring for right modules.
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md), using the identity on scalars.

## Proof depends on

- [Equality criterion for left cosets of a subgroup](../../../../GroupTheory/group-basics/left-coset-equality-criterion.md)
- [A left coset is in bijection with its subgroup](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/the-inversion-bijection-for-left-and-right-coset/a-left-coset-is-in-bijection-with-its-subgroup.md)

## Expansion

Group the finite support of $u$ by left coset and pull each part back to $H$ by left translation. The formula gives a family with finite support even if the transversal is infinite. Right multiplication by elements of $H$ stays inside each left coset.

## Sources

- The statement and argument are derived here.
