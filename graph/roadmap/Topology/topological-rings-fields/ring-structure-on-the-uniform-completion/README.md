# Ring structure on the uniform completion

Let $R$ be a ring with a uniform structure for which subtraction is uniformly continuous and the induced topology makes $R$ a topological ring. Its separated uniform completion carries a ring structure: addition and negation extend those of $R$, the unit is the image of the unit of $R$, and completed multiplication extends multiplication on $R$. No commutativity is assumed.

## Idea

Multiplication need not be uniformly continuous on the entire product. Its additivity in each variable lets one extend it compatibly with the additive completion instead. For a field, extending inversion poses an additional question near zero: inversion must carry Cauchy filters with no cluster point at zero to Cauchy filters, with the field separated.

## Statements

- [Ring structure on the uniform completion (`UniformSpace.Completion.ring`)](ring-structure-on-the-uniform-completion.md)

## In Mathlib

- [The completed ring is a field for a topological field with compatible additive uniformity satisfying the completable-field condition](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/UniformField.lean#L148 "UniformSpace.Completion.instField")
