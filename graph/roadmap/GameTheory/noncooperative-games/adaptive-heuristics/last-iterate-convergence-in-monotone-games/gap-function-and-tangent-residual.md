# Gap function of a variational inequality

Let $E$ be a real inner product space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a set and $z \in E$ a point. The *gap function* of $F$ on $\mathcal{Z}$ has at $z$ the value

$$
\mathrm{Gap}(z) = \sup_{z' \in \mathcal{Z}} \langle F(z), z - z' \rangle,
$$

taken to be $0$ when $\mathcal{Z}$ is empty or when these values are unbounded above.

See [Sign and zeros of the gap function](sign-and-zeros-of-the-gap-function.md) for the link with solutions of the variational inequality, [Attainment of the gap function and the tangent residual](attainment-of-the-gap-function-and-the-tangent-residual.md) for when the supremum is a maximum, [Unilateral improvements and the gap function](unilateral-improvements-and-the-gap-function.md) for its meaning in games, and [Bound of the gap function by the tangent residual](bound-of-the-gap-function-by-the-tangent-residual.md). See also [Smooth monotone game and monotone variational inequality](smooth-monotone-game-variational-inequality.md) for the operators of games.

## Remarks

The source's claims beyond the statement above. If $\mathcal{Z}$ is nonempty and compact, the supremum is a maximum, in any real inner product space, since $z' \mapsto \langle F(z), z - z' \rangle$ is continuous.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
