# Epimorphic projections and exactness on towers

In an abelian category with limits of countable inverse sequences, the following conditions are equivalent. Write towers with arrows from $n+1$ to $n$, starting at $n=1$.

1. In every tower of epimorphisms, all limit projections are epimorphisms.
2. Whenever $0\to A_n\to B_n\to C_n\to0$ is a levelwise short exact sequence of towers and every transition of $A$ is epic, the sequence $0\to\varprojlim A_n\to\varprojlim B_n\to\varprojlim C_n\to0$ is exact.

The second condition makes no assumption on the transition maps of $B$ or $C$.

## Depends on

- [Abelian categories](../../../CategoryTheory/additive-and-abelian-categories/abelian-categories/statement.md)
- [Functor categories](../../../CategoryTheory/categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md), for inverse sequences indexed by the positive integers in reverse order.
- [Limit of a diagram](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [Short exact complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-complexes/statement.md)

## Proof depends on

- [The pullback condition for a commutative square](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)
- [The refinement test for epimorphisms](../../../CategoryTheory/additive-and-abelian-categories/subobjects-images-and-serre-subcategories/the-refinement-test-for-epimorphisms/statement.md)
- [Exactness as equality of image and kernel](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/exactness-as-equality-of-image-and-kernel/statement.md)

## Expansion

Pull back each $B_n\to C_n$ to the single object $L=\varprojlim C_n$. For a lift at level $n$, first lift its prescribed value in $C_{n+1}$ after an epimorphic refinement. The discrepancy at level $n$ lies in $A_n$ and can be corrected after a further refinement. Apply the projection condition to this tower of pullbacks. Conversely, map a tail of an epimorphic tower to the constant tower on its first term and check the transitions on the kernels.

## Sources

- The statement and argument are derived here.
