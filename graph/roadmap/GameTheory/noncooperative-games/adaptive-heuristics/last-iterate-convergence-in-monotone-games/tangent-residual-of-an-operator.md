# Tangent residual of an operator

Let $E$ be a real Hilbert space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a set and $z \in E$ a point. The *tangent residual* of $F$ on $\mathcal{Z}$ has at $z$ the value

$$
r^{\tan}(z) = \inf\{ \lVert F(z) + c \rVert : c \in N_{\mathcal{Z}}(z) \},
$$

where $N_{\mathcal{Z}}(z)$ is the [normal cone](normal-cone-of-a-set-in-a-hilbert-space.md) of $\mathcal{Z}$ at $z$, the set of the vectors $c$ with $\langle c, z' - z \rangle \le 0$ for every $z' \in \mathcal{Z}$.

See [Attainment of the gap function and the tangent residual](attainment-of-the-gap-function-and-the-tangent-residual.md) for the infimum as a minimum, and [Bound of the gap function by the tangent residual](bound-of-the-gap-function-by-the-tangent-residual.md).

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
