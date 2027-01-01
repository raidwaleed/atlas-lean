# Unilateral improvements and the gap function

Consider finitely many players $i$. Player $i$ has a nonempty compact convex action set $\mathcal{X}_i$ in a real Hilbert space $E_i$ and a cost $f_i : \prod_j E_j \to \mathbb{R}$ that is continuously differentiable on the whole product. For every joint action $x$, that is $x_j \in \mathcal{X}_j$ for all $j$, the cost $a \mapsto f_i(a, x_{-i})$ is convex on $\mathcal{X}_i$; here $(a, x_{-i})$ is $x$ with the action of player $i$ replaced by $a$.

The product $\prod_i E_i$ carries the sum of the inner products. Let $\mathcal{Z} = \prod_i \mathcal{X}_i$, let $F(x) = \bigl(\nabla_{x_i} f_i(x)\bigr)_i$ collect the gradients of the costs in the players' own actions, and let $\mathrm{Gap}(z) = \sup_{z' \in \mathcal{Z}} \langle F(z), z - z' \rangle$ be the [gap function](gap-function-and-tangent-residual.md) of $F$ on $\mathcal{Z}$. Then for every $z \in \mathcal{Z}$

$$
\sum_i \Bigl( f_i(z) - \min_{x_i' \in \mathcal{X}_i} f_i(x_i', z_{-i}) \Bigr) \le \mathrm{Gap}(z).
$$

See [Smooth monotone game and monotone variational inequality](smooth-monotone-game-variational-inequality.md) for monotone games with action sets in $\mathbb{R}^{d_i}$.

## Remarks

The source's claims beyond the statement above. The inequality holds in particular for the monotone games of the page linked above. For them it is enough that the costs are continuously differentiable near $\mathcal{Z}$: convexity gives $f_i(z) - f_i(x_i', z_{-i}) \le \langle \nabla_{x_i} f_i(z), z_i - x_i' \rangle$ for every $x_i' \in \mathcal{X}_i$, and the sum over $i$, at minimizers $x_i'$, is at most $\mathrm{Gap}(z)$.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228.
