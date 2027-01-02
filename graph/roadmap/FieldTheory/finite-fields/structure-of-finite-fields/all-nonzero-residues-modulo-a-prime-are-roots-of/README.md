# All nonzero residues modulo a prime are roots of unity

For a prime natural number $p$, the subgroup of units $u\in(\mathbb Z/p\mathbb Z)^\times$ satisfying $u^{p-1}=1$ is the whole unit group. This includes $p=2$. This is Fermat's little theorem for the units modulo $p$.

## Idea

There are $p-1$ units in $(\mathbb Z/p\mathbb Z)^\times$. By Lagrange's theorem the order of each unit $u$ divides $p-1$, so $u^{p-1}=1$.

## Statements

- [Roots of unity of order dividing the prime minus one](roots-of-unity-of-order-dividing-the-prime-minus.md) — `ZMod.rootsOfUnity_eq_top`.

## In Mathlib

- [Field operations on residues modulo a prime](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Field/ZMod.lean#L30 "ZMod.instField")
