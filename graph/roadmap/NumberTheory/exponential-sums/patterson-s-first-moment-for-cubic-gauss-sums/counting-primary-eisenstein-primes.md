# Counting primary Eisenstein primes

Let $\omega=e^{2\pi i/3}$, $O=\mathbb Z[\omega]$ and $N(p)=|p|^2$. Call a prime element $p\in O$ primary if $p\equiv1\pmod{3O}$, and let $\pi_O(X)$ be the number of primary prime elements with $N(p)\le X$, counted as elements, so that conjugate primes count separately. Then

$$
\pi_O(X)\,\frac{\log X}{X}\to1\qquad(X\to\infty).
$$

## Depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the ring $O$ as the ring of integers of $\mathbb Q(\sqrt{-3})$

## Proof depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
- [Norm division for the half-integral imaginary orders](../../algebraic-number-theory/quadratic-fields/euclidean-quadratic-rings-and-units/half-integral-norm-division.md), in the case $k=1$: $O$ is a principal ideal domain
- [Prime number theorem for the residue-class prime count](../../distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/tendsto-prime-counting-mod-mul-log-div.md)

## Expansion

A good expansion first compares the notion of a primary element, up to its sign convention, with Chapter 9 of the book cited below. It then states separately:

- that an element of $O$ prime to $3$ has exactly one associate congruent to $1$ modulo $3O$;
- the number of primary primes above each rational prime, and their norms.

## Sources

- The main result is derived here.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate Texts in Mathematics 84, Springer, 1990, Chapter 9 (not read; unverified), for primes and primary elements of $\mathbb Z[\omega]$.
