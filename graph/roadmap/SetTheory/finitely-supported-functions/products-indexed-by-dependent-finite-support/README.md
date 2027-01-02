# Products indexed by dependent finite support

Suppose index equality is decidable, each fibre has a zero with decidable nonzero predicate, and the target is a commutative monoid. Given a dependent finitely supported function $f$ and maps $g_i$ from the fibres to the target, its support product is the product of $g_i(f(i))$ over the nonzero coordinates of $f$.

## Idea

Even when $g_i(0)$ need not be one, an index with zero input is omitted rather than included as a factor.

## Statements

- [Products indexed by dependent finite support (`DFinsupp.prod`)](the-construction-in-detail.md).

## In Mathlib

- [Closure in a submonoid when every factor at a nonzero coordinate belongs to it](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/DFinsupp/Submonoid.lean#L41 "dfinsuppProd_mem").
