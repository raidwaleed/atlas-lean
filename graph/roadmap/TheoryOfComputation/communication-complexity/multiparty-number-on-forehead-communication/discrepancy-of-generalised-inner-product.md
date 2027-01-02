# Discrepancy of generalised inner product on cylinder intersections

Let $k \ge 2$ and $n \ge 1$ be integers and let $X = \{0, 1\}^n$. For $x_1, \dots, x_k \in X$, with $x_{i,j}$ the $j$-th bit of $x_i$, the *generalised inner product* is

$$
\mathrm{GIP}(x_1, \dots, x_k) = \sum_{j=1}^{n} \prod_{i=1}^{k} x_{i,j} \bmod 2.
$$

A *cylinder intersection* is a set $S = C_1 \cap \dots \cap C_k \subseteq X^k$ such that, for each $i$, whether $(x_1, \dots, x_k)$ belongs to $C_i$ does not depend on $x_i$. The *cube norm* $\|f\|_\square \ge 0$ of a function $f : X^k \to \mathbb R$ is defined by

$$
\|f\|_\square^{2^k} = \mathbb E \prod_{\omega \in \{0,1\}^k} f(x_1^{\omega_1}, \dots, x_k^{\omega_k}),
$$

where the $x_i^0$ and $x_i^1$ are independent and uniform in $X$; the mean on the right is not negative. Then, for $x_1, \dots, x_k$ independent and uniform in $X$ and every cylinder intersection $S$,

$$
\Bigl| \mathbb E\bigl[ (-1)^{\mathrm{GIP}(x_1, \dots, x_k)} \, \mathbf 1_S(x_1, \dots, x_k) \bigr] \Bigr| \le \bigl\| (-1)^{\mathrm{GIP}} \bigr\|_\square^2 = \bigl( 1 - 2^{1-k} \bigr)^{n/2^{k-1}} \le e^{-n/4^{k-1}}.
$$

## Expansion

Write $\mathbf 1_S = \varphi_1 \cdots \varphi_k$, where $\varphi_i$ takes values in $\{0, 1\}$ and does not depend on $x_i$. For $i = k, k-1, \dots, 2$ in turn, take the absolute value of the mean over $x_i$ with the other variables fixed, leave out the factor $\varphi_i$, which does not depend on $x_i$ and is at most $1$, and apply the Cauchy–Schwarz inequality, which replaces $x_i$ by two independent copies $x_i^0, x_i^1$. After these $k - 1$ steps, the $2^{k-1}$-th power of the left side is at most the mean, over the copies of $x_2, \dots, x_k$, of the absolute value of the mean over $x_1$ of the product of the signs $(-1)^{\mathrm{GIP}}$ over the $2^{k-1}$ choices of copies. This is the $2^k$-th power of the cube norm of $(-1)^{\mathrm{GIP}}$, which is the mean of the square of the inner mean, because here the inner mean is $0$ or $1$: the product of the signs is $-1$ to the power $\sum_j x_{1,j} \prod_{i \ge 2} (x_{i,j}^0 + x_{i,j}^1)$, and its mean over $x_1$ is $1$ if $\prod_{i \ge 2} (x_{i,j}^0 + x_{i,j}^1)$ is even for every $j$, and $0$ otherwise. For each $j$ this product is odd with probability $2^{1-k}$, independently for different $j$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Babai, Nisan and Szegedy for the discrepancy bound for generalised inner product, compare the statement and its constants with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Babai, N. Nisan and M. Szegedy, "Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs", *Journal of Computer and System Sciences* 45 (1992) (not read; unverified).
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020 (not read; unverified).
