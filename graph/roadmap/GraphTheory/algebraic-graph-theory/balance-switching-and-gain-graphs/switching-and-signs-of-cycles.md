# Switching of signed graphs and the signs of cycles

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$. A *signature* of $G$ is a function $\sigma \colon E \to \{1, -1\}$. The *sign* of a cycle of $G$ under $\sigma$ is the product of the values of $\sigma$ on its edges.

For a function $\zeta \colon V \to \{1, -1\}$ the signature $\sigma^\zeta$, obtained from $\sigma$ by *switching* with $\zeta$, is given by

$$\sigma^\zeta(uv) = \zeta(u) \, \sigma(uv) \, \zeta(v) \qquad (uv \in E).$$

Let $\sigma$ and $\tau$ be signatures of $G$. Then every cycle of $G$ has the same sign under $\sigma$ and under $\tau$ if and only if $\tau = \sigma^\zeta$ for some $\zeta \colon V \to \{1, -1\}$.

## Expansion

If $\tau = \sigma^\zeta$, then in the product along a cycle each vertex of the cycle contributes $\zeta(v)^2 = 1$, since it lies on two edges of the cycle. Conversely, suppose that all cycles have the same sign under $\sigma$ and $\tau$. Then every cycle has the sign $1$ under the product signature $\sigma \tau$, so it has an even number of edges with $\sigma \tau = -1$. By Harary's theorem there is a function $\zeta \colon V \to \{1, -1\}$ with $\sigma(uv) \tau(uv) = \zeta(u) \zeta(v)$ for every edge $uv$, and this says that $\tau = \sigma^\zeta$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Zaslavsky for the relation between switching and the signs of circles, compare the statement for simple graphs with it and give the place.

## Depends on

None.

## Proof depends on

- [Harary's balance theorem](../../social-networks/balance-of-signed-graphs/exists-side-iff-forall-is-cycle-even.md)

## Sources

- T. Zaslavsky, "Signed graphs", *Discrete Applied Mathematics* 4 (1982), 47–74 (not read; unverified).
