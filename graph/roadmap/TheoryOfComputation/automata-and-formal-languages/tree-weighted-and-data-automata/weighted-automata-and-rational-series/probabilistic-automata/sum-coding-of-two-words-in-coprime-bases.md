# Sum coding of two words in coprime bases

Let $s,t\ge 1$ be integers and let $b\ge s+2$ and $c\ge t+2$ be integer bases
with $\gcd(b,c)=1$. For a finite word $u=u_1\cdots u_m$ over $\{1,\ldots,s\}$
and a finite word $v=v_1\cdots v_n$ over $\{1,\ldots,t\}$, set

$$
F(u,v)=r_b(u)+r_c(v)
=\sum_{i=1}^{m}u_i b^{-i}+\sum_{j=1}^{n}v_j c^{-j}.
$$

Either or both words may be empty, with each empty sum equal to zero.
The map $F$ from ordered pairs of such words to the rational numbers is
injective. For any two pairs, of possibly different lengths,

$$
F(u,v)=F(u',v')\quad\Longrightarrow\quad u=u'\ \text{and}\ v=v'.
$$

## Depends on

None.

## Proof depends on

- [Unique finite positive-digit radix fractions](unique-finite-positive-digit-radix-fractions.md), for the bounds and injectivity in each base.
- [An integer linear combination equal to the greatest common divisor](../../../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/b-zout-coefficients-computed-by-the-euclidean-al/an-integer-linear-combination-equal-to-the-great.md)
- [Binomial theorem in a commutative semiring](../../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md), applied over the integers.

## Expansion

Isolate the denominator condition on a signed difference of word values in
each base, including differences involving the empty word.

## Sources

- The result is derived here.
