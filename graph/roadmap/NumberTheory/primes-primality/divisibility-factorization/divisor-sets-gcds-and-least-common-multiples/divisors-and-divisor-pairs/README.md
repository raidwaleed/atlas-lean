# Divisors and divisor pairs

For a positive natural number $n$, its divisor antidiagonal is the finite set of ordered pairs $(a,b)$ of natural numbers with $ab=n$. At $n=0$ the set is defined to be empty, rather than the infinite set of solutions of $ab=0$.

## Idea

For $n=12$, choosing $a=3$ forces $b=4$. Choosing $a=4$ gives a different ordered pair. At $n=1$ this distinction disappears: the only pair is $(1,1)$.

## Statements

- [Ordered divisor pairs of a natural number](ordered-divisor-pairs-of-a-natural-number.md) — `Nat.divisorsAntidiagonal`.

## In Mathlib

- [`Nat.divisors`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Divisors.lean#L59 "Nat.divisors") — gives the finite set of possible first coordinates: the positive divisors of $n$, with the empty set at zero.
- [`Nat.mem_divisorsAntidiagonal`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Divisors.lean#L135 "Nat.mem_divisorsAntidiagonal") — membership is equivalent to the product equation together with $n\ne0$.
