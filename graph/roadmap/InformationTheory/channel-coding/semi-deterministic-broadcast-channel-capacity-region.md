# Marton's inner bound is tight for semi-deterministic two-receiver broadcast channels

Let $(\mathcal X, p(y_1, y_2 \mid x), \mathcal Y_1 \times \mathcal Y_2)$ be a [two-receiver discrete memoryless broadcast channel](two-receiver-discrete-memoryless-broadcast-channel.md), with finite sets $\mathcal X$, $\mathcal Y_1$ and $\mathcal Y_2$. Suppose that the channel is semi-deterministic: $Y_1$ is a function of $X$, that is, some function $f : \mathcal X \to \mathcal Y_1$ gives $p(y_1 \mid x) = 1$ when $y_1 = f(x)$ and $p(y_1 \mid x) = 0$ otherwise.

Let $\mathcal R_{\mathrm M}$ be the set of rate pairs $(R_1, R_2)$ with $R_1 \ge 0$, $R_2 \ge 0$, $R_1 \le I(U_1; Y_1)$, $R_2 \le I(U_2; Y_2)$ and $R_1 + R_2 \le I(U_1; Y_1) + I(U_2; Y_2) - I(U_1; U_2)$ for some finite sets $\mathcal U_1$ and $\mathcal U_2$, some joint probability mass function $p(u_1, u_2)$ of auxiliary variables $U_1 \in \mathcal U_1$ and $U_2 \in \mathcal U_2$ and some function $\phi : \mathcal U_1 \times \mathcal U_2 \to \mathcal X$, where the input is $X = \phi(U_1, U_2)$ and $(U_1, U_2, Y_1, Y_2)$ has the law $p(u_1, u_2)\, p(y_1, y_2 \mid \phi(u_1, u_2))$ and the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) is in bits. Then the channel's private-message capacity region is the closure of $\mathcal R_{\mathrm M}$ in $\mathbb R^2$.

## Depends on

- [Two-receiver discrete memoryless broadcast channel and its private-message capacity region](two-receiver-discrete-memoryless-broadcast-channel.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Marton's inner bound for the two-receiver broadcast channel](marton-inner-bound-for-the-two-receiver-broadcast-channel.md)

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–32 (script letters denote finite sets) (not read; unverified); Lecture Notes 9, p. 9–20 (Theorem 2, Marton's inner bound) and p. 9–21 (the bound is tight for semi-deterministic channels) (not read; unverified). <https://arxiv.org/abs/1001.3404v4>
