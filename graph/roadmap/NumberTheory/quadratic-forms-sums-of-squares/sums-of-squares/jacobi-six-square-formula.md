# Jacobi's formula for sums of six squares

For an integer $n \ge 1$ let $r_6(n)$ be the number of $(x_1, \dots, x_6) \in \mathbb{Z}^6$ with $x_1^2 + \dots + x_6^2 = n$; different orders and signs are counted separately. Let $\chi(d) = 1$ if $d \equiv 1 \pmod 4$, $\chi(d) = -1$ if $d \equiv 3 \pmod 4$ and $\chi(d) = 0$ if $d$ is even. Then

$$
r_6(n) = 16 \sum_{d \mid n} \chi\Bigl( \frac{n}{d} \Bigr) d^2 - 4 \sum_{d \mid n} \chi(d)\, d^2 ,
$$

where $d$ runs over the positive divisors of $n$.

## Expansion

For $\tau$ in the upper half-plane let $\vartheta(\tau) = \sum_{m \in \mathbb{Z}} e^{\pi i m^2 \tau}$. Let $G_1(\tau)$ be the sum of $\chi(d) (c\tau + d)^{-3}$ over the pairs of integers $(c, d)$ with $c$ even and $d$ odd, let $G_2(\tau)$ be the sum of $\chi(c) (c\tau + d)^{-3}$ over those with $c$ odd and $d$ even, and put $F = G_1 - i G_2$. Both $\vartheta^6$ and $F$ are unchanged under $\tau \mapsto \tau + 2$ and are multiplied by $i \tau^3$ under $\tau \mapsto -1/\tau$. The product formula for $\vartheta$ shows that it has no zero in the upper half-plane. The quotient $F/\vartheta^6$ has a finite limit at the cusp $i\infty$, where $\vartheta$ tends to $1$. At the cusp $1$ both functions vanish, and the transformation rules allow only orders of vanishing in $\frac34 + \mathbb{Z}$; the order of $\vartheta^6$ is $\frac34$, so the quotient has a finite limit there too. The maximum principle then shows that the quotient is constant. The Fourier expansions of $G_1$ and $G_2$, which follow from the partial fraction expansion of the cotangent, give the formula. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grosswald's book for the formula for the number of representations as a sum of six squares, compare the statement with it and give the place.

## Depends on

- [Representation numbers of sums of squares](representation-numbers-of-sums-of-squares/representation-number.md)

## Proof depends on

- [Modular transformation of the Jacobi theta function](../../modular-forms-q-series/theta-q-series-partitions/theta-modular-transformation.md)
- [Jacobi triple product identity](../../modular-forms-q-series/theta-q-series-partitions/jacobi-triple-product/jacobi-triple-product.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Sources

- E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, 1985 (not read; unverified).
