# Fourth moment of the determinant of a random matrix with independent entries

Let $n \ge 1$ and let $A = (a_{ij})$ be an $n \times n$ matrix whose $n^2$ entries are independent real random variables, not necessarily with the same distribution. Suppose that $E[a_{ij}] = 0$, $E[a_{ij}^2] = 1$ and $E[a_{ij}^4] = m$ for all $i$ and $j$, with one finite number $m$. Then

$$
E\bigl[ (\det A)^4 \bigr] = (n!)^2 \sum_{s=0}^{n} \frac{(m - 3)^s}{s!} \cdot \frac{(n - s + 1)(n - s + 2)}{2},
$$

where $(m - 3)^0 = 1$, also for $m = 3$. Equivalently, $E[(\det A)^4] / (n!)^2$ is the coefficient of $t^n$ in the power series

$$
\frac{e^{(m - 3) t}}{(1 - t)^3}.
$$

## Expansion

Write $(\det A)^4$ as a sum over four permutations of the columns. By independence the expectation of each product is a product over the rows. A row in which the four permutations take the same value contributes $m$, a row in which two values occur twice each contributes $1$, and every other row contributes $0$. For standard normal entries the numbers are the same, with $3$ in place of $m$. So write $m = 3 + (m - 3)$ and expand: for the $s$ rows in which $m - 3$ is chosen the four permutations agree, and the other rows give the fourth moment for a normal matrix of size $n - s$. For a matrix of size $k$ with independent standard normal entries the squared determinant has the law of a product of independent chi-square variables with $1, \dots, k$ degrees of freedom, and so the fourth moment is $(k!)^2 (k + 1)(k + 2)/2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Nyquist, Rice and Riordan for the fourth moment of a random determinant, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Leibniz formula for the determinant](../../../determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The integral of a product of independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md), for the squared distance of a normal vector from a subspace
- [Chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md), for its second moment

## Sources

- H. Nyquist, S. O. Rice and J. Riordan, "The distribution of random determinants", *Quarterly of Applied Mathematics* 12 (1954), 97–104 (not read; unverified).
