# Marton's inner bound for the two-receiver broadcast channel

Let $(\mathcal X, p(y_1, y_2 \mid x), \mathcal Y_1 \times \mathcal Y_2)$ be a [two-receiver discrete memoryless broadcast channel](two-receiver-discrete-memoryless-broadcast-channel.md), with finite sets $\mathcal X$, $\mathcal Y_1$ and $\mathcal Y_2$. Let $U_1$ and $U_2$ be auxiliary variables with values in finite sets $\mathcal U_1$ and $\mathcal U_2$ and with any joint probability mass function $p(u_1, u_2)$, let $\phi : \mathcal U_1 \times \mathcal U_2 \to \mathcal X$ be any function, and send the input $X = \phi(U_1, U_2)$ through the channel, so that $(U_1, U_2, Y_1, Y_2)$ has the law $p(u_1, u_2)\, p(y_1, y_2 \mid \phi(u_1, u_2))$.

Then every rate pair $(R_1, R_2)$ with $R_1 \ge 0$, $R_2 \ge 0$,

$$R_1 \lt I(U_1; Y_1), \qquad R_2 \lt I(U_2; Y_2), \qquad R_1 + R_2 \lt I(U_1; Y_1) + I(U_2; Y_2) - I(U_1; U_2)$$

is achievable for private messages. Here the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) is in bits. This is the private-message form of the bound with two auxiliary variables and no common auxiliary variable.

## Depends on

- [Two-receiver discrete memoryless broadcast channel and its private-message capacity region](two-receiver-discrete-memoryless-broadcast-channel.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

None.

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–32 (script letters denote finite sets) (not read; unverified); Lecture Notes 9, p. 9–20 (Theorem 2, Marton's inner bound) (not read; unverified). <https://arxiv.org/abs/1001.3404v4>
