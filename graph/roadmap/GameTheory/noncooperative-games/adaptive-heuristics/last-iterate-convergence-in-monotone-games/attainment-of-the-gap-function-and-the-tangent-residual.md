# Attainment of the gap function and the tangent residual

Let $E$ be a real Hilbert space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a set and $z \in E$ a point. Let $\mathrm{Gap}(z)$ be the [gap function](gap-function-and-tangent-residual.md), the supremum of $\langle F(z), z - z' \rangle$ over $z' \in \mathcal{Z}$, and $r^{\tan}(z)$ the [tangent residual](tangent-residual-of-an-operator.md), the infimum of $\lVert F(z) + c \rVert$ over the vectors $c$ of the [normal cone](normal-cone-of-a-set-in-a-hilbert-space.md) $N_{\mathcal{Z}}(z)$.

1. If $\mathcal{Z}$ is compact and nonempty, there is $z' \in \mathcal{Z}$ with $\mathrm{Gap}(z) = \langle F(z), z - z' \rangle$.
2. For every set $\mathcal{Z}$ there is $c \in N_{\mathcal{Z}}(z)$ with $r^{\tan}(z) = \lVert F(z) + c \rVert$.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
