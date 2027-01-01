# Absolute values on a semiring

Let $R,S$ be semirings, with a partial order on $S$. An absolute value is a multiplicative map $v:R→S$ such that $v(x)≥0$, $v(x)=0$ exactly when $x=0$, and $v(x+y)≤v(x)+v(y)$ for all $x,y$. Here $x,y\in R$; multiplicative means $v(xy)=v(x)v(y)$. Do not require $v(1)=1$ as additional data.

## Idea

Multiplicativity controls products exactly, whereas addition only gives an upper bound: cancellation can make the sum smaller.

## Statements

- [The axioms of an absolute value](the-axioms-of-an-absolute-value.md) (`AbsoluteValue`)

## In Mathlib

- [The absolute value of an integer unit](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/AbsoluteValue/Int.lean#L29 "AbsoluteValue.map_units_int") (`Algebra/Order/AbsoluteValue/Int`)
