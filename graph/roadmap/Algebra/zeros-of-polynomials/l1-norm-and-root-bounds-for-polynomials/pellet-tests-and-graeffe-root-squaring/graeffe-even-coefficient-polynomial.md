# The even coefficient polynomial for Graeffe iteration

Let $R$ be a commutative semiring, for example $\mathbb C$, let $X$ and $Y$ be indeterminates over $R$, and let $P(X)=\sum_{i=0}^{n}b_iX^i$ be any [polynomial](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) in $R[X]$. The **even coefficient polynomial** of $P$ is

$$E_P(Y)=\sum_{j=0}^{\lfloor n/2\rfloor}b_{2j}Y^j\in R[Y].$$

The coefficient of $X^{2j}$ in $P$ becomes the coefficient of $Y^j$ in $E_P$, for every integer $j\ge0$.

## Remarks

If all the even-position coefficients of $P$ vanish, then $E_P=0$. The converse holds too. Both are derived here from the coefficients of $E_P$.

The source works with complex polynomials of degree $n\ge2$.

The source cited below is the 2016 arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §3.2, Definition 2 (p. 14), the formula for $F_e$.
