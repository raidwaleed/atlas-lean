# Spectral radius from the quasispectrum

For an element $a$ of a possibly nonunital ring carrying a module structure over a normed field $K$, the spectral radius is the supremum in $[0,∞]$ of the norms of the scalars in the $K$-quasispectrum of $a$. In this field-scalar setting the quasispectrum contains zero; a nonzero $\lambda\in K$ belongs to it if $u=-\lambda^{-1}\cdot a$ is not quasiregular. Quasiregular means some $v\in A$ satisfies both $v+u+uv=0$ and $u+v+vu=0$.

## Idea

Using the quasispectrum allows the definition to cover a ring without a unit. Taking the supremum retains radial size without requiring the extremal norm to be attained.

## Statements

- [The supremum of scalar norms in the quasispectrum](the-supremum-of-scalar-norms-in-the-quasispectru.md) (`spectralRadius`)

## In Mathlib

- [The spectral radius from norms of powers in a complex Banach algebra](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L153 "spectrum.spectralRadius_eq_gelfandRadius") (`Analysis/Normed/Algebra/GelfandFormula`)
