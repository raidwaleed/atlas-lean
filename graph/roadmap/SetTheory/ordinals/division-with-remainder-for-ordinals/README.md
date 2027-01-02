# Division with remainder for ordinals

For ordinals $a$ and $b\ne 0$, the quotient $a/b$ is the largest ordinal $q$ with $bq\le a$. The remainder $a\bmod b$ is the ordinal difference $a-b(a/b)$: it is the unique tail left after the initial segment of order type $b(a/b)$. Thus $b(a/b)+(a\bmod b)=a$. For $b=0$ the quotient is zero by convention and the remainder is $a$, so the same identity holds.

## Idea

For $a=\omega+1$ and $b=\omega$, one full block of type $\omega$ is followed by one extra point. This gives quotient one and remainder one.

## Statements

- [Reconstruction from ordinal quotient and remainder (`Ordinal.div_add_mod`)](reconstruction-from-ordinal-quotient-and-remaind.md).

## In Mathlib

- [The remainder is strictly less than the nonzero divisor](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L731 "Ordinal.mod_lt").
