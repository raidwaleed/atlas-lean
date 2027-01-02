# Capacity region of the degraded two-receiver broadcast channel

Let $(\mathcal X, p(y_1, y_2 \mid x), \mathcal Y_1 \times \mathcal Y_2)$ be a [two-receiver discrete memoryless broadcast channel](two-receiver-discrete-memoryless-broadcast-channel.md), with finite sets $\mathcal X$, $\mathcal Y_1$ and $\mathcal Y_2$, and let $p(y_1 \mid x)$ and $p(y_2 \mid x)$ be its conditional marginals. Suppose that the channel is stochastically degraded: some conditional probability mass function $q(y_2 \mid y_1)$ gives $p(y_2 \mid x) = \sum_{y_1} p(y_1 \mid x)\, q(y_2 \mid y_1)$ for all $x \in \mathcal X$ and $y_2 \in \mathcal Y_2$.

Then the channel's private-message capacity region consists of the rate pairs $(R_1, R_2)$ with $R_1 \ge 0$, $R_2 \ge 0$, $R_1 \le I(X; Y_1 \mid U)$ and $R_2 \le I(U; Y_2)$ for some joint probability mass function $p(u, x)$ of an auxiliary variable $U$, with values in a finite set $\mathcal U$ of size $|\mathcal U| \le \min\{|\mathcal X|, |\mathcal Y_1|, |\mathcal Y_2|\} + 1$, and the input $X$, where $(U, X, Y_1, Y_2)$ has the law $p(u, x)\, p(y_1, y_2 \mid x)$. Here the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) and the [conditional mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md) are in bits.

## Depends on

- [Two-receiver discrete memoryless broadcast channel and its private-message capacity region](two-receiver-discrete-memoryless-broadcast-channel.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Conditional mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

None.

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–32 (script letters denote finite sets) (not read; unverified); Lecture Notes 5, p. 5–20 (degraded channels), p. 5–22 (Theorem 2, the region for degraded channels) and p. 5–23 (the auxiliary variable reaches the outputs only through the input) (not read; unverified). <https://arxiv.org/abs/1001.3404v4>
