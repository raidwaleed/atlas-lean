# Self-adjoint elements as differences of positive parts

Let $A$ be a possibly nonunital topological star ring with a compatible real module action commuting with multiplication on both sides and a nonunital continuous functional calculus for self-adjoint elements. For each self-adjoint $a∈A$, subtracting its negative part from its positive part gives $a$. Self-adjoint means $a^{\ast}=a$. The positive and negative parts are obtained from $t\mapsto\max(t,0)$ and $t\mapsto\max(-t,0)$ by functional calculus.

## Idea

For a real spectral value $t$, the difference between the positive parts of $t$ and $-t$ is $t$. The calculus carries this scalar identity back to the algebra.

## Statements

- [Subtracting the negative part from the positive part](subtracting-the-negative-part-from-the-positive.md) (`CFC.posPart_sub_negPart`)

## In Mathlib

- [Monotonicity of the positive part in a commutative algebra](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/CStarAlgebra/Commutative/PosPart.lean#L61 "CStarAlgebra.posPart_mono") (`Analysis/CStarAlgebra/Commutative/PosPart`)
- [Writing arbitrary elements with four nonnegative components](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/CStarAlgebra/SpecialFunctions/PosPart.lean#L63 "CStarAlgebra.exists_sum_four_nonneg") (`Analysis/CStarAlgebra/SpecialFunctions/PosPart`)
