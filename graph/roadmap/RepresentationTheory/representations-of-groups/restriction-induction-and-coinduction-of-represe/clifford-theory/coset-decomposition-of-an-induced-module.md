# Coset decomposition of an induced module

Let $k$ be a field, $H$ a subgroup of a group $G$, and $S$ a left $k[H]$-module. For $g \in G$ put $g \otimes S = \{g \otimes s : s \in S\} \subseteq k[G] \otimes_{k[H]} S$. Then:

1. $g \otimes S$ depends only on the left coset $gH$, and $s \mapsto g \otimes s$ is an isomorphism of $k$-vector spaces $S \to g \otimes S$;
2. $k[G] \otimes_{k[H]} S$ is the internal direct sum of the subspaces $g \otimes S$, one for each left coset $gH$;
3. $x(g \otimes S) = xg \otimes S$ for all $x, g \in G$.

Neither $G$ nor the index of $H$ is assumed finite.

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Balanced](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Monoid algebra and group algebra](../../representations-as-modules-over-monoid-algebras/monoid-algebra.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md), using the identity on scalars.
- [Internal direct sum decompositions](../../../../Algebra/graded-structures/internal-direct-sum-decompositions/statement.md)
- [Pure tensors in the balanced quotient](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/mk.md)
- [Equality criterion for left cosets of a subgroup](../../../../GroupTheory/group-basics/left-coset-equality-criterion.md)

## Proof depends on

- [A right module basis of the group algebra from left cosets](a-right-module-basis-of-the-group-algebra-from-left-cosets.md)
- [Balanced tensor products of direct sums of right modules](balanced-tensor-products-of-direct-sums-of-right-modules.md)
- [Axiom of choice for indexed families of sets](../../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md)
- [Transport of a balanced tensor product by equivariant isomorphisms](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/congr.md)
- The regular right module gives $A\otimes_A S\simeq S$ by $a\otimes s\mapsto as$ (ATLAS, `TensorProduct.Balanced.leftUnitor`).
- [Moving a scalar across a balanced tensor](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balance.md)
- [Left action on the generating tensors of the induced module](../../../../Algebra/categories-of-algebraic-structures/modules/induction-along-associative-ring-homomorphisms/smul-tensor.md)
- [Inclusion of a summand in an external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/inclusion-of-a-summand.md)

## Expansion

Choose representatives $t_c$ and decompose the group algebra as a right module. Transport the tensor product along this decomposition, distribute it over the direct sum and use the regular module identification in each summand. The resulting map from the direct sum of copies of $S$ sends the $c$-th copy by $s\mapsto t_c\otimes s$. For $g=t_c h$, changing representatives composes this map with the invertible action of $h$ on $S$. Left multiplication then permutes the indexed summands, also when $S=0$.

Comparison with the finite-group statement and proof in Webb remains open.

## Related results

- [Decomposition of an induced module into coset summands](induced-module-coset-decomposition.md), for finite groups over a commutative ring.

## Sources

- The main result is derived here.
- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, Proposition 4.3.1 and proof, pp. 54–55, for finite $G$ over a commutative ring.
