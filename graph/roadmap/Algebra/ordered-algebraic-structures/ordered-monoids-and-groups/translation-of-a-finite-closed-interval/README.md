# Translation of a finite closed interval

Let $A$ be an additive commutative monoid with a partial order. Assume translation preserves and reflects order, every comparison $x\le y$ has an additive remainder $y=x+d$, and closed intervals are finite. For $a,b,c\in A$, translating each member of the finite interval $[a,b]$ by $x\mapsto c+x$ gives exactly the finite interval $[c+a,c+b]$.

## Idea

Translation cannot identify two different elements, since it reflects order. In the reverse direction a point above the translated lower endpoint can be written as that endpoint plus a remainder; this recovers an element of the original interval.

## Statements

- [Translation of a finite closed interval](statement.md) — `Finset.map_add_left_Icc`.

## In Mathlib

- [Translation carries the multiset interval to the interval of the translated endpoints — `Multiset.map_add_left_Icc`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Interval/Multiset.lean#L28 "Multiset.map_add_left_Icc")
