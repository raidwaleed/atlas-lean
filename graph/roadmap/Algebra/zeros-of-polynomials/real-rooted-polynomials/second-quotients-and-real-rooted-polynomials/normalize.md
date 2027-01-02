# Normalizing the first two coefficients

Let $P(z)=\sum_{j=0}^m a_j z^j$ have degree $m\ge2$ over $\mathbb C$, with $a_j\ne0$ for every $j$. The polynomial

$$Q(z)=a_0^{-1}P\bigl((a_0/a_1)z\bigr)$$

has constant and linear coefficients equal to one and the same second quotients $q_j$ as $P$. The coefficients of $P$ are recovered from $a_0,a_1$ and these quotients by

$$a_k=\frac{a_1^k}{a_0^{k-1}\prod_{j=2}^{k}q_j^{\,k+1-j}},\qquad 2\le k\le m.$$

The change of variable rescales all roots by the same nonzero factor and preserves their multiplicities.

## Depends on

- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Root multiplicity of a polynomial](../../subspace-polynomials-over-finite-fields/root-multiplicity.md).

## Proof depends on

- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Comparing adjacent ratios by second quotients](comparing-adjacent-ratios-by-second-quotients.md)
- [Scaling a polynomial through its coefficients](../../../polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/coefficient-transformation.md).
- [Root multiplicity under a regular scaling factor](../../../polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/multiplicity.md).
- Multiplying a polynomial by a nonzero constant preserves divisibility by every power of a linear factor. Finite products in a commutative field can be reordered.

## Expansion

Compare $P$ with $1+z+\cdots+z^m$ to compute the adjacent ratios, then count how often $q_j$ occurs in the product through index $k$. For multiplicities, express $Q$ as a nonzero constant times the polynomial with roots scaled by $a_1/a_0$, the reciprocal of the argument scale.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, (1)–(2) and the scaling observation, p. 1; §2, normalization before (6), p. 5.
