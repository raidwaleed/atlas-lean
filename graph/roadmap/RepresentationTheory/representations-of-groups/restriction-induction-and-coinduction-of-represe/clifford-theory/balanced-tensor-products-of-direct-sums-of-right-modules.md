# Balanced tensor products of direct sums of right modules

Let $k$ be a field and $A$ an associative unital $k$-algebra, not necessarily commutative. Let $(M_i)_{i\in I}$ be any family of right $A$-modules and let $S$ be a left $A$-module. All actions are unital and the underlying $k$-actions are by restriction. Give the direct sum its coordinatewise right action. Then there is a $k$-linear isomorphism

$$
\left(\bigoplus_{i\in I} M_i\right)\otimes_A S
\longrightarrow \bigoplus_{i\in I}(M_i\otimes_A S),\qquad
(m_i)_i\otimes s\longmapsto (m_i\otimes s)_i.
$$

Its inverse sends $m\otimes s$ in summand $i$ to $\iota_i(m)\otimes s$, where $\iota_i$ inserts into coordinate $i$. The tensor products are the quotients of the tensor products over $k$ by the relations $ma\otimes s=m\otimes as$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ring with identity](../../../../Algebra/rings-and-fields/ring-with-identity.md), with a unital map from $k$ to its center for the algebra structure.
- [Module over a semiring](../../../../Algebra/modules/module.md), applied to the opposite ring for a right module.
- [Formal sums of bilinear generators](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md), for the tensor product over $k$.
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Linear equivalences](../../../../Algebra/modules/semilinear-equivalences/statement.md), using the identity on scalars.
- [The external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/statement.md)
- [Inclusion of a summand in an external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/inclusion-of-a-summand.md)
- [Balanced tensor product](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Pure tensors in the balanced quotient](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/mk.md)
- [Balancing relations](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balance-relations.md)

## Proof depends on

- [Moving a scalar across a balanced tensor](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balance.md)
- [Descent of a balanced bilinear map](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/lift.md)
- [Linear maps determined by pure tensors](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/hom-ext.md)
- [Evaluation of an induced additive map on a summand](../../../../Algebra/graded-structures/the-external-direct-sum/induced-map-on-a-summand.md)

## Expansion

The coordinate formula is balanced and its output is supported inside the support of the input family. Descend the formula for each summand of the inverse separately, then sum the maps on finite supports. Check the composites on pure tensors and on pure tensors inserted into one summand.

## Related results

- [Tensoring distributes over an indexed direct sum](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md), for tensoring over a commutative semiring.

## Sources

- The statement and argument are derived here.
