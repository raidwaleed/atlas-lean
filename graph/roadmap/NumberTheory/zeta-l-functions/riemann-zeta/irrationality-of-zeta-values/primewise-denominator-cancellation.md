# Primewise denominator cancellation for a family of linear forms

Let $L$ be an additive subgroup of $\mathbb R$ and let $I$ be a finite set with a distinguished index $0\in I$. For each $i\in I$ let $H_i$ be real and $A_i,B_i,P_i$ positive integers. Put

$$
D_k=\operatorname{lcm}(1,\ldots,k)\quad(k\ge 1),\qquad C_i=D_{A_i}^2D_{B_i}.
$$

Suppose that for every $i\in I$,

$$
C_iH_i\in L,\qquad P_0 H_i=P_i H_0.
$$

Take an integer $N$ at least as large as every $A_i$ and $B_i$. For each prime $p$ let $v_p(u)$ be the largest integer $e\ge 0$ for which $p^e$ divides the positive integer $u$. Define

$$
\nu_p=\max_{i\in I}\bigl(v_p(P_0)-v_p(P_i)\bigr),\qquad
\Phi=\prod_{\sqrt N<p\le\min(A_0,B_0)}p^{\nu_p},
$$

where the product is over primes and an empty product is $1$. Then

$$
\frac{C_0 H_0}{\Phi}\in L.
$$

The indices realizing the maxima may depend on the prime.

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)
- [The maximal power dividing a natural number](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/the-p-adic-valuation-on-natural-numbers/the-maximal-power-dividing-a-natural-number.md), for $v_p$
- [Factorization exponents of a finite lcm](../../../../Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/factorization-exponents.md), for the finite least common multiples

## Proof depends on

- [Factorization exponents of a finite lcm](../../../../Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/factorization-exponents.md), for the orders of the factors of $C_i$
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [An integer linear combination equal to the greatest common divisor](../../../primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/b-zout-coefficients-computed-by-the-euclidean-al/an-integer-linear-combination-equal-to-the-great.md), for removing one prime factor at a time
- [Additive subgroups are closed under multiplication by integer images](../../../../GroupTheory/group-basics/group-operations-and-identities/integer-products-in-additive-subgroups.md)

## Expansion

Separate the valuation bound for the least common multiples from the simultaneous cancellation of prime powers. Allow zero exponents and repeated forms.

## Sources

- For the motivating denominator convention: W. Zudilin, *Arithmetic of linear forms involving odd zeta values*, Journal de Théorie des Nombres de Bordeaux 16 (2004), §5, Lemma 10, p. 267 (not read; unverified). The additive subgroup statement and proof are derived here.
