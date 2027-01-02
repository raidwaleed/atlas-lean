# Wilson’s factorial criterion for primality

Let $n\in\mathbb N$ with $n\ne1$. It is prime if and only if $(n-1)!$ represents $-1$ in $\mathbb Z/n\mathbb Z$. For $n=0$, the natural subtraction gives $0!=1$ and the residue ring is $\mathbb Z$, so both sides are false.

## Idea

Modulo a prime, inverse pairs contribute one to the product of the nonzero residues. Modulo a composite there is a nonunit among the prospective factors.

## Statements

- [A factorial congruence characterising the primes](a-factorial-congruence-characterising-the-primes.md) — `Nat.prime_iff_fac_equiv_neg_one`.

## In Mathlib

- [`ZMod.cast_descFactorial`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/Factorial.lean#L39 "ZMod.cast_descFactorial") — a descending-factorial identity in the residue ring.
