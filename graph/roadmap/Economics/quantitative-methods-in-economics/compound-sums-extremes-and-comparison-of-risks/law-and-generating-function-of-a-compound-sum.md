# Law and generating function of a compound sum

Let $N$ be a random variable with values in $\{0, 1, 2, \dots\}$, and let $X_1, X_2, \dots$ be independent real random variables with the same law $\mu$, such that the sequence $(X_i)_{i \ge 1}$ is independent of $N$. Let $S = \sum_{i=1}^{N} X_i$, with $S = 0$ when $N = 0$. Write $\mu^{*n}$ for the $n$-fold convolution power of $\mu$, where $\mu^{*0}$ is the unit mass at $0$. Then, for every Borel set $B \subseteq \mathbb{R}$,

$$P(S \in B) = \sum_{n=0}^{\infty} P(N = n)\, \mu^{*n}(B).$$

If moreover the $X_i$ take values in $\{0, 1, 2, \dots\}$, put $G_N(z) = E[z^N]$, $G_X(z) = E[z^{X_1}]$ and $G_S(z) = E[z^S]$ for complex $z$ with $|z| \le 1$, where $z^0 = 1$ for every $z$. Then $|G_X(z)| \le 1$ and

$$G_S(z) = G_N(G_X(z)) \qquad \text{for all } |z| \le 1.$$

## Expansion

On the event $\{N = n\}$ the sum $S$ equals $X_1 + \dots + X_n$, which is independent of $N$ and has law $\mu^{*n}$; summing over $n$ gives the first formula. For integer severities, $E[z^{X_1 + \dots + X_n}] = G_X(z)^n$ by independence, and the same decomposition, for the function $z^S$ of absolute value at most $1$, gives the second one. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Kaas, Goovaerts, Dhaene and Denuit for the distribution of a compound sum by convolutions and for its generating function, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer (not read; unverified).
