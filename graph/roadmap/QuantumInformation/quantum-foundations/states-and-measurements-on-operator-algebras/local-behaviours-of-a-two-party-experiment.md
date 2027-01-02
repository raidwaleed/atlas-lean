# Local behaviours of a two-party experiment

Alice and Bob each choose one of finitely many measurements and read one of finitely many outcomes. Let $X$ and $Y$ be the finite nonempty sets of their settings, and $A$ and $B$ the finite nonempty sets of their outcomes. A *behaviour* is a family of probability distributions $P(\cdot, \cdot \mid x, y)$ on $A \times B$, one for each pair of settings $(x, y) \in X \times Y$. Read $P(a, b \mid x, y)$ as the probability that Alice's measurement $x$ gives $a$ and Bob's measurement $y$ gives $b$.

The behaviour is *local* if there are a probability space $(\Lambda, \mu)$ and, for each $x$ and $y$, measurable functions $\lambda \mapsto p_A(\cdot \mid x, \lambda)$ and $\lambda \mapsto p_B(\cdot \mid y, \lambda)$ with values in the probability distributions on $A$ and on $B$, such that

$$P(a, b \mid x, y) = \int_\Lambda p_A(a \mid x, \lambda)\, p_B(b \mid y, \lambda)\, d\mu(\lambda)$$

for all $a$, $b$, $x$ and $y$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md): deterministic strategies and shared randomness

## Sources

- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell nonlocality", Reviews of Modern Physics 86 (2014), 419–478, https://doi.org/10.1103/RevModPhys.86.419, Section II.A and Section II.A.2, equation (11), p. 424 (with a probability density on $\Lambda$, and with the same numbers of settings and outcomes for both parties).
