# Strict left limits in the order topology

Let $X$ be a linear order with its order topology, $Y$ a topological space and $f:X\to Y$. At $a\in X$, use the strict left filter: neighbourhoods of $a$ restricted to $x<a$. If this filter is trivial or $f$ has no limit along it, the defined left limit is $f(a)$. Otherwise it is a chosen limit along that filter; uniqueness is not assumed.

## Idea

Strict inequality excludes the point whose left limit is being computed. For instance a step function on the real line can have left limit zero at a point where its value is one. At a least point, by contrast, there is no approach from the left.

## Statements

- [The strict left limit (`Function.leftLim`)](the-strict-left-limit.md)

## In Mathlib

- [A criterion for left neighbourhoods pulled back to a subset to be its filter of upper tails](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Order/AtTopBotIxx.lean#L41 "comap_coe_nhdsLT_eq_atTop_iff")
- [Every strict left neighbourhood filter refines the punctured neighbourhood filter](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Order/LeftRight.lean#L59 "nhdsLT_le_nhdsNE")
- [If some point lies strictly above $a$, the intervals $(a,b)$ with $a<b$ form a basis for the strict right neighbourhoods of $a$ in the order topology, the mirror image of the left-hand case](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Order/LeftRightNhds.lean#L91 "nhdsGT_basis_of_exists_gt")
