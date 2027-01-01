# Approximate local min-max equilibria over a polytope

Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be a function, let a polytope be given by finitely many affine inequalities $g_j(x,y)\le0$, and let $\varepsilon$ and $\delta$ be real numbers. A point $(x,y)\in[0,1]^{d_1}\times[0,1]^{d_2}$ is feasible if it satisfies these inequalities. A feasible point $(x^*,y^*)$ is an **$(\varepsilon,\delta)$-local min-max equilibrium** if

$$
f(x^*,y^*)<f(x,y^*)+\varepsilon\ \ \text{for all feasible }(x,y^*)\text{ with }\|x-x^*\|\le\delta,
$$

$$
f(x^*,y^*)>f(x^*,y)-\varepsilon\ \ \text{for all feasible }(x^*,y)\text{ with }\|y-y^*\|\le\delta ,
$$

where $\|\cdot\|$ is the Euclidean norm.

## Remarks

The source's claims beyond the statement above. Let $f$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz) with $G,L>0$, and let $\varepsilon,\delta>0$.

Regimes: **trivial** if $\delta<\varepsilon/G$ ([every feasible point qualifies](../regimes-of-approximate-local-min-max-equilibria/trivial-regime-of-approximate-local-min-max-equilibria.md)); **local** if $\delta<\sqrt{2\varepsilon/L}$, where such equilibria [always exist](../regimes-of-approximate-local-min-max-equilibria/existence-of-approximate-local-min-max-equilibria-in-the-local-regime.md) if the feasible set is nonempty; **global** if $\delta$ is comparable to the diameter of the feasible set, where existence is not guaranteed. The condition that the feasible set is nonempty is added here; without a feasible point there is no equilibrium. Take the instances of the page on [approximate fixed points](../regimes-of-approximate-local-min-max-equilibria/approximate-fixed-points-of-the-joint-and-the-coordinate-slice-projections.md). Finding an approximate fixed point of projected gradient descent-ascent for them, and finding such an equilibrium with rational coordinates when $m$ is replaced by rational $\varepsilon,\delta>0$ in binary with $L\delta^2 < 2\varepsilon$, are computationally equivalent, in the sense of that page. See the page on [PPAD-completeness](local-min-max-ppad-complete.md) for the source's statement.

For the rest of this section let the feasible set be nonempty. Write $K$ for the feasible polytope, $\Pi_K$ for Euclidean projection onto it, and $K(y)=\{x:(x,y)\in K\}$, $K(x)=\{y:(x,y)\in K\}$ for its slices. The coordinate-slice map $(x,y)\mapsto\bigl(\Pi_{K(y)}(x-\nabla_xf(x,y)),\,\Pi_{K(x)}(y+\nabla_yf(x,y))\bigr)$, for $(x,y)\in K$, need not map $K$ into itself: for $K=\{(x,y)\in[0,1]^2:x+y\le1\}$ and $f=-x+y$ it sends $(0,0)$ to $(1,1)\notin K$. The joint map

$$
F(x,y)=\Pi_K\bigl(x-\nabla_xf(x,y),\ y+\nabla_yf(x,y)\bigr),\qquad (x,y)\in K,
$$

is a continuous self-map of $K$, so it has fixed points by Brouwer; every fixed point of $F$ satisfies the coordinate-slice conditions $x=\Pi_{K(y)}(x-\nabla_xf(x,y))$ and $y=\Pi_{K(x)}(y+\nabla_yf(x,y))$. For the instances described on the linked page, computing approximate fixed points of the two maps is [computationally equivalent](../regimes-of-approximate-local-min-max-equilibria/approximate-fixed-points-of-the-joint-and-the-coordinate-slice-projections.md) (Daskalakis–Skoulakis–Zampetakis, Definition 3.8 and the proof of Theorem 5.2).

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623.
