# When prefix products are least common multiples of divisor products

Fix an integer $N\ge1$ and nonzero elements $b_1,\ldots,b_N$ of a commutative gcd-domain $R$. For $1\le n\le N$ set

$$
a_n=\prod_{d\mid n} b_d,\qquad P_n=\prod_{j=1}^n b_j,
$$

where the divisors are positive. The following conditions are equivalent:

1. For every $1\le n\le N$, the element $P_n$ is a least common multiple of $a_1,\ldots,a_n$.
2. Whenever $1\le j<n\le N$ and $j\nmid n$, every common divisor of $b_j$ and $b_n$ is a unit.

The second condition concerns only pairs incomparable under divisibility. No choice of preferred associates or prime factorization in $R$ is required. For $N=1$ the first condition is automatic and the second is empty.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md): the domain and its gcd convention.
- [The universal property of a finite least common multiple](../the-universal-property-of-a-finite-least-common/statement.md): the divisibility test, independent of the choice of associate.

## Proof depends on

- None beyond the statement prerequisites; the argument uses only divisibility, least common multiples and cancellation in the domain.

## Expansion

Check the source for the unit convention. In the induction step separate the proper divisors of $n$ from the smaller indices not dividing $n$. Prove the product rule for relatively prime elements without a Bézout identity.

## Sources

- Andrzej Nowicki, *Strong divisibility and lcm-sequences*, American Mathematical Monthly 122 (2015), 958–966, DOI 10.4169/amer.math.monthly.122.10.958. The finite criterion is derived in the contributing change.
