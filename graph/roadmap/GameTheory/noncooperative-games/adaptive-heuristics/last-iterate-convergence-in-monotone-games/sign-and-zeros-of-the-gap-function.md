# Sign and zeros of the gap function

Let $E$ be a real inner product space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a compact set and $z \in \mathcal{Z}$. Let $\mathrm{Gap}(z) = \sup_{z' \in \mathcal{Z}} \langle F(z), z - z' \rangle$ be the [gap function](gap-function-and-tangent-residual.md) at $z$. Then

$$
\mathrm{Gap}(z) \ge 0,
$$

and $\mathrm{Gap}(z) = 0$ if and only if $z$ solves the variational inequality

$$
\langle F(z), z' - z \rangle \ge 0 \qquad \text{for every } z' \in \mathcal{Z}.
$$

See [Smooth monotone game and monotone variational inequality](smooth-monotone-game-variational-inequality.md) for this variational inequality in games.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
