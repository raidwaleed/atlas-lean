# Population collapse along positive trajectories of the Elite-dominated HANDY model

Fix parameters of the [Elite-dominated HANDY model](elite-dominated-handy-model.md), constant or time-dependent as described there. Let $(B_{\mathrm{Env}},B_{\mathrm{Stor}},C,E):\mathbb{R}\to\mathbb{R}^4$ be differentiable at every $t\ge0$ and satisfy the equations of the model at every $t\ge0$. The derivative at $t=0$ is the two-sided one. Put $B=B_{\mathrm{Env}}+B_{\mathrm{Stor}}$, and suppose that

$$
B_{\mathrm{Env}}(0)\ge0,\qquad B_{\mathrm{Stor}}(0)\ge0,\qquad B(0)>0,\qquad C(0)>0,\qquad E(0)>0.
$$

Then $(B,C,E)$ is an [H$^*$ trajectory](h-star-trajectories-in-handy-type-models.md), and $C(t)\to0$ and $E(t)\to0$ as $t\to\infty$.

See [Population collapse along H$^*$ trajectories in HANDY-type models](population-collapse-in-elite-dominated-handy-type-models.md) for the convergence of $C$ and $E$ to $0$ along every H$^*$ trajectory.

## Remarks

If only $B(0),C(0),E(0)>0$ is supposed, $C(t)\to0$ and $E(t)\to0$ as $t\to\infty$ still hold. For $B_{\mathrm{Stor}}(0)<0$, however, $(B,C,E)$ is not an H$^*$ trajectory. This is not part of the formal statement.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3, Propositions 4–5, Theorem 6 and Proposition 8, <https://doi.org/10.48550/arXiv.1908.02870>.
