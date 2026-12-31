# The odd coefficient polynomial for Graeffe iteration

Let $R$ be a commutative semiring, $X,Y$ indeterminates over $R$ and $P\in R[X]$. Write $b_i$ for the coefficient of $X^i$ in $P$, taking missing coefficients to be zero. The **odd coefficient polynomial** $O_P\in R[Y]$ has coefficient $b_{2j+1}$ at $Y^j$ for every integer $j\ge 0$. Thus for $P$ of degree $n\ge 1$,

$$
O_P(Y)=\sum_{j=0}^{\lfloor(n-1)/2\rfloor} b_{2j+1}Y^j.
$$

This includes the case $R=\mathbb C$ and $n\ge 2$. In particular, the coefficient $b_1$ of $X$ becomes the constant coefficient of $O_P$. If every odd coefficient vanishes, as for a constant or zero polynomial, then $O_P=0$.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016 arXiv preprint, §3.2, Definition 2 (p. 14), the formula for $F_o$.
