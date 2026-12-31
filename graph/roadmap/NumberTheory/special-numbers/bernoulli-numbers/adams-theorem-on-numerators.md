# Adams's theorem on numerators of Bernoulli numbers

Let $B_m$ be the $m$-th Bernoulli number, let $m \ge 2$ be an even integer, and let $p$ be a prime number such that $p - 1$ does not divide $m$. If $r \ge 0$ is an integer and $p^r$ divides $m$, then $p^r$ divides the numerator of $B_m$ in lowest terms.

## Expansion

As $p - 1$ does not divide $m$, there is a positive integer $a$ prime to $p$ with $a^m \not\equiv 1 \pmod p$, for example a primitive root modulo $p$. Voronoi's congruence with $N = p^r$ shows that $(a^m - 1)\, U_m$ is congruent modulo $p^r$ to a multiple of $m$, where $U_m$ is the numerator of $B_m$. So $p^r$ divides $(a^m - 1)\, U_m$, and $a^m - 1$ is prime to $p$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Ireland and Rosen for the theorem of Adams on the numerators of Bernoulli numbers, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Voronoi's congruence for Bernoulli numbers](voronoi-congruence.md)

## Sources

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, 1990 (not read; unverified).
