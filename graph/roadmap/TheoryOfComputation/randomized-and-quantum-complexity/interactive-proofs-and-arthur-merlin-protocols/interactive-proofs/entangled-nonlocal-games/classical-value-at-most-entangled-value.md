# The classical value of a two-prover game is at most its entangled value

Let $G$ be a [two-prover one-round game](../../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md) with nonempty answer sets, $\mathrm{val}(G)$ its classical value, and $\mathrm{val}^*(G)$ its [entangled value](entangled-strategies-and-entangled-value.md), the supremum of the winning probability over all finite-dimensional entangled strategies. Then

$$\mathrm{val}(G) \le \mathrm{val}^*(G).$$

## Proof sketch

Deterministic strategies are one-dimensional entangled strategies. For answer functions $f : X \to A$ and $g : Y \to B$ take $H_A = H_B = \mathbb{C}$ and $\psi = 1 \otimes 1$, let $P^x_a$ be $1$ if $a = f(x)$ and $0$ otherwise, and let $Q^y_b$ be $1$ if $b = g(y)$ and $0$ otherwise. This strategy answers $f(x)$ and $g(y)$ with probability $1$, so it wins with the same probability as $f$ and $g$.

## Sources

- R. Cleve, P. Høyer, B. Toner and J. Watrous, "Consequences and Limits of Nonlocal Strategies", IEEE Conference on Computational Complexity, 2004 (not read; unverified).
- Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE", arXiv:2001.04383, 2020 (not read; unverified).
