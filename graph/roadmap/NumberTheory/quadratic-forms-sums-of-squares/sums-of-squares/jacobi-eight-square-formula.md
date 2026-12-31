# Jacobi's formula for sums of eight squares

For an integer $n \ge 1$ let $r_8(n)$ be the number of $(x_1, \dots, x_8) \in \mathbb{Z}^8$ with $x_1^2 + \dots + x_8^2 = n$; different orders and signs are counted separately. Then

$$
r_8(n) = 16 \sum_{d \mid n} (-1)^{n + d} d^3 ,
$$

where $d$ runs over the positive divisors of $n$.

## Expansion

For $\tau$ in the upper half-plane let $\vartheta(\tau) = \sum_{m \in \mathbb{Z}} e^{\pi i m^2 \tau}$, and let $E(\tau)$ be the sum of $(c \tau + d)^{-4}$ over the pairs of integers $(c, d)$ with $c + d$ odd. Both $\vartheta^8$ and $E$ are unchanged under $\tau \mapsto \tau + 2$ and are multiplied by $\tau^4$ under $\tau \mapsto -1/\tau$. The product formula for $\vartheta$ shows that it has no zero in the upper half-plane. The quotient $E/\vartheta^8$ has a finite limit at the cusp $i\infty$, where $\vartheta$ tends to $1$, and at the cusp $1$, where $\vartheta^8$ vanishes to the first order and $E$ at least to the first order. The maximum principle then shows that the quotient is constant. The Fourier expansion of $E$, which follows from the partial fraction expansion of the cotangent, gives the formula. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grosswald's book for the formula for the number of representations as a sum of eight squares, compare the statement with it and give the place.

## Depends on

- [Representation numbers of sums of squares](representation-numbers-of-sums-of-squares/representation-number.md)

## Proof depends on

- [Modular transformation of the Jacobi theta function](../../modular-forms-q-series/theta-q-series-partitions/theta-modular-transformation.md)
- [Jacobi triple product identity](../../modular-forms-q-series/theta-q-series-partitions/jacobi-triple-product/jacobi-triple-product.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Sources

- E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, 1985 (not read; unverified).
