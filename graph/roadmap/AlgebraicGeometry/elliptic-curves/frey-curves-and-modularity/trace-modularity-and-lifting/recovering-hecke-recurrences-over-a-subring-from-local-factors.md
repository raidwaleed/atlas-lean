# Recovering Hecke recurrences over a subring from local factors

Let $S\subseteq\mathbb C$ be a unital subring. Suppose $a:\mathbb N\to\mathbb C$ has $a_0=0$, $a_1=1$ and $a_{mn}=a_m a_n$ for coprime positive $m,n$. For each prime $p$ let $c_p,e_p\in S$ satisfy the formal identity

$$(1-c_p X+e_p X^2)\sum_{j\ge0}a_{p^j}X^j=1.$$

Then every $a_n$ lies in $S$, $a_p=c_p$ and for every prime $p$ and $n\ge0$,

$$a_{pn}+e_p a_{n/p}=a_p a_n,$$

where $a_{n/p}$ means zero when $p\nmid n$. This includes constant and linear local denominators.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Arithmetic function on the positive integers](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/arithmetic-function.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Hecke relations give multiplicativity and local factors](../../../../NumberTheory/algebraic-number-theory/galois-representations/hecke-relations-of-primitive-forms/hecke-relations-multiplicative.md), for the product convention in the reverse direction.

## Proof depends on

- Coefficients of a product and of the unit series (Mathlib, `PowerSeries.coeff_mul` and `PowerSeries.coeff_one`).
- A natural number greater than one has a prime divisor, and the full power of that prime splits off with a cofactor not divisible by the prime (Mathlib, `Nat.exists_prime_and_dvd` and `Nat.exists_eq_pow_mul_and_not_dvd`).

## Expansion

Compare the linear coefficient before setting up the prime-power induction. For positive $n$ split off $p^j$ and use multiplicativity on the remaining cofactor. Check $j=0$ separately from the two-term step and check the constant Fourier coefficient separately from all positive indices.

## Sources

- The statement and argument are derived here.
