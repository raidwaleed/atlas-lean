# A binomial bound under a prime-free interval

Let $n$ be a natural number greater than $2$. Suppose every prime greater than $n$ is greater than $2n$. Then

$$\binom{2n}{n}\le (2n)^{\lfloor\sqrt{2n}\rfloor}\,4^{\lfloor 2n/3\rfloor}.$$

Bertrand’s postulate guarantees a prime in $(n,2n]$, so the hypothesis is impossible and the conditional bound holds vacuously. It is the upper estimate used for a contradiction in the proof of the postulate.

## Idea

For $n\ge512$, multiplying the proposed upper bound by $n$ gives $n\binom{2n}{n}\le 4^n$. But the central binomial coefficient satisfies the opposite strict bound $4^n<n\binom{2n}{n}$. The interval therefore cannot be prime-free.

## Statements

- [Bounding the middle coefficient without a prime in the upper half](bounding-the-middle-coefficient-without-a-prime.md) — `centralBinom_le_of_no_bertrand_prime`.

## In Mathlib

- [`Nat.exists_prime_lt_and_le_two_mul`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Bertrand.lean#L224 "Nat.exists_prime_lt_and_le_two_mul") — Bertrand's postulate, with the upper endpoint included.
