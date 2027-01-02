# Normal cone of a set in a Hilbert space

Let $E$ be a real Hilbert space, $\mathcal{Z} \subseteq E$ a set and $z \in E$ a point. The *normal cone* of $\mathcal{Z}$ at $z$ is the closed convex cone

$$
N_{\mathcal{Z}}(z) = \{ c \in E : \langle c, z' - z \rangle \le 0 \text{ for every } z' \in \mathcal{Z} \}.
$$

The point $z$ need not lie in $\mathcal{Z}$, and for empty $\mathcal{Z}$ the normal cone is all of $E$.

See [Tangent residual of an operator](tangent-residual-of-an-operator.md) for its use with variational inequalities.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
