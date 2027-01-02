# Prime powers and multiplicities

For a natural number $n$, there exist a prime $p$ and a positive integer $k$ with $n=p^k$ if and only if exactly one prime divides $n$. Here $1$ has no prime divisor and every prime divides $0$, so neither is a prime power.

## Idea

Counting distinct primes forgets the exponent but keeps the distinction that matters here: $81=3^4$ has only the prime divisor $3$, whereas $45=3^2\cdot5$ has two. Counting prime factors with repetition instead would give the wrong test.

## Statements

- [One prime divisor characterises prime powers](one-prime-divisor-characterises-prime-powers.md) — `isPrimePow_iff_unique_prime_dvd`.

## In Mathlib

- [`Nat.maxPowDvdDiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/MaxPowDiv.lean#L35 "Nat.maxPowDvdDiv") — for base $p>1$ and input $n>0$, extracts the largest exponent $e$ with $p^e\mid n$ and the remaining quotient; for $p\le1$ or $n=0$ it returns $(0,n)$.
- [`Nat.Prime.emultiplicity_pow_self`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Multiplicity.lean#L93 "Nat.Prime.emultiplicity_pow_self") — for a prime $p$, its multiplicity in the pure power $p^k$ is exactly $k$.
