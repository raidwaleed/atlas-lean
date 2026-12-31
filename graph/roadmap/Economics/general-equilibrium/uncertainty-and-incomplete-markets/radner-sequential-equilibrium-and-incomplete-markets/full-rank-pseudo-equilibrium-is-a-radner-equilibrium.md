# A full-rank pseudo-equilibrium defines a Radner equilibrium

When every utility is monotone and the payoff matrix of a pseudo-equilibrium has full column rank, pricing each asset at the sum of its state payoffs and giving each consumer the unique portfolio that replicates their transfers turns it into a Radner sequential equilibrium.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, consumption sets $X_i = \mathbb{R}_+^{L(1+|S|)}$, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, with payoff matrix $V(p_1)$, $V_{s,j}(p_1) = p_s \cdot A_{s,j}$. Suppose that every utility $U_i$ is monotone: $U_i(x) \le U_i(y)$ whenever $x, y \in X_i$ and $x \le y$ coordinatewise.

**Theorem.** Let $(p^*, M^*, (x_i^*)_{i \in I})$, with $p^* = (p_0^*, p_1^*)$, be a [pseudo-equilibrium](real-asset-pseudo-equilibrium.md) with $\operatorname{rank} V(p_1^*) = J$. Then $M^* = \operatorname{im} V(p_1^*)$, and for every $i \in I$ there is exactly one $\theta_i^* \in \mathbb{R}^J$ with

$$
V(p_1^*) \, \theta_i^* = \big(p_s^* \cdot (x_{i,s}^* - \omega_{i,s})\big)_{s \in S}.
$$

With the asset prices $q^* \in \mathbb{R}^J$, $q_j^* = \sum_{s \in S} V_{s,j}(p_1^*)$, the tuple $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ is a [Radner sequential equilibrium](radner-sequential-equilibrium.md).

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Proof depends on

- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md): $\operatorname{im}V(p_1^*)\subseteq M^*$, the budget sets $B_i(p^*,M^*)$, optimality of $x_i^*$ there, commodity market clearing, and $p^*$ strictly positive.
- [Real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md): $\dim M^*=J$.
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md): $\operatorname{rank}V(p_1^*)=\dim\operatorname{im}V(p_1^*)=J$, so $\operatorname{im}V(p_1^*)=M^*$, a subspace of equal finite dimension (Mathlib, `Submodule.eq_of_le_of_finrank_eq`).
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md): the kernel of $\theta\mapsto V(p_1^*)\theta$ on $\mathbb R^J$ has dimension $J-J=0$ (Mathlib, `LinearMap.finrank_range_add_finrank_ker`), so it is the zero subspace (Mathlib, `Submodule.finrank_eq_zero`) and the map is injective (Mathlib, `LinearMap.ker_eq_bot`), which gives the uniqueness of $\theta_i^*$ and $\sum_i\theta_i^*=0$ from $V(p_1^*)\sum_i\theta_i^*=\sum_i\tau_i(p^*,x_i^*)=0$, where commodity clearing gives zero aggregate transfers (Mathlib, `Matrix.mulVec_sum`, `dotProduct_sum`, `Finset.sum_sub_distrib`).
- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md): the sequential budget constraints, with $q^*\cdot\theta=\sum_s(V(p_1^*)\theta)_s$ (Mathlib, `Finset.sum_comm`, `Finset.sum_mul`).
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md): the three conditions of a Radner sequential equilibrium, and $p_0^*,p_s^*\in\mathbb R_+^L\setminus\{0\}$.
- Optimality uses the monotonicity of $U_i$: a Radner-feasible $(x_i,\theta_i)$ is dominated coordinatewise by a plan in $B_i(p^*,M^*)$, obtained by adding $d_s/p^*_{s,1}$ units of good $1$ in state $s$, where $d_s=(V\theta_i)_s-p^*_s\cdot(x_{i,s}-\omega_{i,s})\ge0$ is the date-$1$ slack; adding $c$ units of good $1$ raises $p^*_s\cdot y_s$ by $c\,p^*_{s,1}$ (single-coordinate dot product), so $\tau_i(y_i)=V\theta_i\in M^*$, and the present-value inequality of the pseudo-budget follows from the original date-$0$ budget (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). Credited only for the pseudo-equilibrium and its present-value price normalisation, as formulated on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, lines 5–13), which credited that paper. The Radner sequential equilibrium and the economy are as on their own pages. The result above is derived here.
