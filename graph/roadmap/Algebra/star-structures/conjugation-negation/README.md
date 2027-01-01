# Conjugation-negation

Let $G$ be an additive group, let $R$ be a commutative semiring with an additive, product-reversing involution $r\mapsto r^*$, and let $f:G\to R$. Conjugation-negation sends $f$ to the function on $G$ whose value at $x$ is $f(-x)^*$.

## Idea

Applying conjugation-negation twice recovers the original function: negating the input twice restores its argument, and taking star twice restores its value.

## Statements

- [Conjugation-negation — definition](statement.md) (`conjneg`)

## In Mathlib

- [Conjugation-negation preserves and reflects pointwise nonnegativity in a star-ordered ring](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Star/Conjneg.lean#L29 "conjneg_nonneg")
