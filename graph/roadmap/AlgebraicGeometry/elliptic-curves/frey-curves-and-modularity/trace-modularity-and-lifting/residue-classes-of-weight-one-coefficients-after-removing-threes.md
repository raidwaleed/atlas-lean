# Residue classes of weight-one coefficients after removing threes

Let $u\in\mathbb C$ satisfy $u^2=-2$. For $3\nmid m$ put $L_m=\mathbb Z$ when $m\equiv1\pmod3$ and $L_m=u\mathbb Z$ when $m\equiv2\pmod3$. Let $N$ be a positive multiple of three and let $a:\mathbb N\to\mathbb C$ be a normalized formal Hecke eigensystem with $a_0=0$ and factors $e_p=0$ at $p\mid N$, $e_p=\chi_{-3}(p)$ otherwise. Suppose

- $a_3=\eta\in\{1,-1\}$;
- $a_q=0$ for each prime $q\ne3$ dividing $N$;
- $a_p\in L_p$ at primes $p\nmid N$.

Then for $j\ge0$ and $m>0$ prime to three, $a_{3^j m}=\eta^j a_m\in L_m$. This coefficient vanishes if $m$ shares a prime divisor with $N$. In particular the whole sequence lies in $\mathbb Z[u]$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Congruence modulo an integer](../../../../GroupTheory/group-basics/congruence-modulo.md)
- [The order $\mathbb Z[\sqrt{-2}]$](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/the-ring-2/README.md)

## Proof depends on

- A prime divisor of an integer greater than one and removal of the full power of three (Mathlib, `Nat.exists_prime_and_dvd` and `Nat.exists_eq_pow_mul_and_not_dvd`).

## Expansion

At primes of the level there is only one term in the recurrence. For $3\nmid m$ use strong induction, writing $m=pn$. The product of elements of $L_p$ and $L_n$ belongs to $L_m$, and if $p\mid n$ then $n/p\equiv m\pmod3$. This keeps the second term in the same additive group, even at prime squares.

## Sources

- The statement and argument are derived here.
