# Binary tree mechanism for differentially private running sums

Let $h \ge 0$ be an integer, $T = 2^h$ and $\varepsilon > 0$. The databases are the streams $x = (x_1, \dots, x_T) \in \mathbb{R}^T$; two streams are neighbours if they differ in at most one entry, and there by at most $1$. For integers $0 \le j \le h$ and $0 \le a < 2^{h - j}$ let

$$I_{j, a} = \{ a 2^j + 1, \dots, (a + 1) 2^j \}, \qquad Y_{j, a} = \sum_{s \in I_{j, a}} x_s + Z_{j, a},$$

where the $Z_{j, a}$ are independent random variables with the [Laplace distribution](../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md) of location $0$ and scale $(h + 1)/\varepsilon$.

For $1 \le t \le T$ write $t = 2^{j_1} + \cdots + 2^{j_r}$ with $j_1 > \cdots > j_r \ge 0$. Then $\{1, \dots, t\}$ is the disjoint union of $r$ consecutive sets $I_{j_1, a_1}, \dots, I_{j_r, a_r}$, and the estimate of the running sum $x_1 + \cdots + x_t$ is

$$S_t = Y_{j_1, a_1} + \cdots + Y_{j_r, a_r}.$$

The following hold.

1. The mechanism that releases all the $Y_{j, a}$ is [$\varepsilon$-differentially private](../differential-privacy/differentially-private.md), and so is the mechanism that releases $(S_1, \dots, S_T)$.
2. For each $t$ the error $S_t - (x_1 + \cdots + x_t)$ has mean $0$ and variance $2 r (h + 1)^2 / \varepsilon^2$, which is at most $2 (h + 1)^3 / \varepsilon^2$.

Each $S_t$ uses only the entries $x_1, \dots, x_t$ and the noise, so it can be released at time $t$.

## Expansion

An entry $x_s$ lies in exactly one of the sets $I_{j, a}$ for each $j$, so a change of one entry by at most $1$ changes the vector of the exact sums by at most $h + 1$ in the $\ell_1$ norm. The vector-valued Laplace mechanism gives the privacy of the $Y_{j, a}$, and post-processing that of the $S_t$. The error of $S_t$ is a sum of $r \le h + 1$ independent Laplace variables, each with variance twice the square of its scale. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chan, Shi and Song for the binary mechanism, its privacy and its error, compare the statement with it and give the place.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)
- [Laplace distribution](../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)

## Proof depends on

- [The Laplace mechanism for vector-valued queries](laplace-mechanism-pi-differentially-priv.md)
- [Post-processing by a measurable map](../differential-privacy/map.md)

## Sources

- T.-H. H. Chan, E. Shi and D. Song, "Private and continual release of statistics", *ACM Transactions on Information and System Security* 14 (2011), Article 26, [doi:10.1145/2043621.2043626](https://doi.org/10.1145/2043621.2043626) (not read; unverified).
