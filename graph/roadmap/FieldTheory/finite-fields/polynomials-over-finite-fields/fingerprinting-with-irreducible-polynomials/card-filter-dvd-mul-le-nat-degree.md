# At most deg H / k irreducible factors of degree at least k

Let $K$ be a domain with unique factorisation, for instance a field, $k$ a natural number, $S$ a
finite set of monic irreducible polynomials of degree at least $k$ over $K$, and $H \ne 0$ a
polynomial over $K$. Then

$$\#\{f \in S : f \mid H\} \cdot k \le \deg H.$$

Distinct monic irreducible polynomials are non-associated primes of $K[X]$, so the product of those
dividing $H$ divides $H$, and its degree is at least $k$ times their number.

Rabin uses this over $\mathbb{Z}_2$ for polynomials of degree exactly $k$, with $k$ prime; that is
the special case. The statement here holds over every domain with unique factorisation, every field
among them, and for every $k$.

## Sources

- M. O. Rabin, *Fingerprinting by random polynomials*, Technical Report TR-15-81, Center for Research in Computing Technology, Harvard University, 1981, Section 4, proof of Theorem 3, equation (6).
