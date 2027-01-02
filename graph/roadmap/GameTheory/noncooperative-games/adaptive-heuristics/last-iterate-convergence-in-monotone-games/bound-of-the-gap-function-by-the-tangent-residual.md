# Bound of the gap function by the tangent residual

Let $E$ be a real Hilbert space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a compact set of diameter $D$ and $z \in \mathcal{Z}$. Let $\mathrm{Gap}(z)$ be the [gap function](gap-function-and-tangent-residual.md), the supremum of $\langle F(z), z - z' \rangle$ over $z' \in \mathcal{Z}$, and $r^{\tan}(z)$ the [tangent residual](tangent-residual-of-an-operator.md), the infimum of $\lVert F(z) + c \rVert$ over the vectors $c$ with $\langle c, z' - z \rangle \le 0$ for every $z' \in \mathcal{Z}$. Then

$$
\mathrm{Gap}(z) \le D \cdot r^{\tan}(z).
$$

## Remarks

The source's claims beyond the statement above. The bound holds in any real inner product space: for every vector $c$ with $\langle c, z' - z \rangle \le 0$ for all $z' \in \mathcal{Z}$, and every $z' \in \mathcal{Z}$, $\langle F(z), z - z' \rangle \le \langle F(z) + c, z - z' \rangle \le D \lVert F(z) + c \rVert$. Take the supremum over $z'$ and then the infimum over $c$.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
