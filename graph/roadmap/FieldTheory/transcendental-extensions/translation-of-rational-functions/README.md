# Translation of rational functions

Let $R$ be a commutative integral domain and $r\in R$. Translation at $r$ is the $R$-algebra endomorphism of the fraction field of $R[X]$ induced by the polynomial substitution $X\mapsto X+r$.

## Idea

The output is another rational function in the translated variable, rather than a sequence of coefficients.

## Statements

- [The Taylor shift on polynomial fractions](translated-variable.md) — `RatFunc.laurent`.

## In Mathlib

- [Effect of translation on the indeterminate](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/Laurent.lean#L93 "RatFunc.laurent_X")
- [Injectivity of translation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/Laurent.lean#L107 "RatFunc.laurent_injective")
