# Loss variation of a player and movement of the other players

Consider a finite game with $m$ players, in which player $j$ has the finite action set $A_j$. Fix a player $i$ whose loss $u_i(s)$ lies in $[0, 1]$ for every pure profile $s \in \prod_j A_j$. For a mixed profile $x = (x_j)_j$, where $x_j$ is a probability vector on $A_j$, the expected loss vector $\ell_i(x) \in [0, 1]^{A_i}$ has at the action $a \in A_i$ the [expected value](../../nash-s-theorem/expected-payoff.md) of $u_i$ when player $i$ plays $a$ and every other player $j$ independently plays $x_j$:

$$
\ell_i(x)(a) = \sum_{s \,:\, s_i = a} \Bigl( \prod_{j \ne i} x_j(s_j) \Bigr)\, u_i(s) .
$$

So $\ell_i(x)$ depends only on the strategies $x_j$ with $j \ne i$. Write $\lVert v \rVert_\infty = \max_a \lvert v(a) \rvert$ and $\lVert x_j - y_j \rVert_1 = \sum_{b \in A_j} \lvert x_j(b) - y_j(b) \rvert$.

1. For any two mixed profiles $x$ and $y$,

    $$
    \lVert \ell_i(x) - \ell_i(y) \rVert_\infty \le \tfrac12 \sum_{j \ne i} \lVert x_j - y_j \rVert_1 \le \sum_{j \ne i} \lVert x_j - y_j \rVert_1 .
    $$

2. For every sequence of mixed profiles $x^0, x^1, x^2, \dots$ and every integer $T \ge 0$,

    $$
    \sum_{t = 1}^{T} \lVert \ell_i(x^t) - \ell_i(x^{t-1}) \rVert_\infty^2 \le (m - 1) \sum_{j \ne i} \sum_{t = 1}^{T} \lVert x_j^t - x_j^{t-1} \rVert_1^2 .
    $$

The sequence in part 2 is arbitrary: the profiles need not come from a learning rule.

See [Optimistic Hedge in a repeated normal-form game](optimistic-hedge-in-games.md) for a learning rule that produces such a sequence of play.

## Proof sketch

For a fixed action $a$, the map $x \mapsto \ell_i(x)(a)$ is multilinear in the strategies of the other players, with coefficients in $[0, 1]$. Change the strategy of one of them at a time (a hybrid argument): changing $x_j$ to $y_j$ with the others fixed alters each coordinate by at most $\tfrac12 \lVert x_j - y_j\rVert_1$, since it is an expectation of a $[0,1]$-valued function under two distributions. Summing over $j \ne i$ gives part 1. The Cauchy–Schwarz inequality for the sum of the $m - 1$ terms $\lVert x_j^t - x_j^{t-1} \rVert_1$ then gives part 2.

## Sources

- V. Syrgkanis, A. Agarwal, H. Luo, R. E. Schapire, "Fast Convergence of Regularized Learning in Games", NeurIPS 2015, arXiv:1507.00407.
