# Tikhonov reduction of metabolic–genetic networks

This page concerns metabolic–genetic networks in which metabolism runs much faster than gene expression. It asks when the intracellular metabolite dynamics can be replaced by their quasi-steady state, which leaves a model in the slow nutrient and macromolecule variables only.

**Model.** A metabolic–genetic network has extracellular nutrients $Y$ (molar amounts; concentrations $y = Y/\vartheta_e$), intracellular metabolites $X$ (molar amounts) and macromolecules (enzymes and other gene products) $P$. These are linked by uptake reactions with fluxes $V_y$, metabolic reactions $V_x$ and biomass-producing reactions $V_p$. Here $S^i_j$ ($i, j \in \{y, x, p\}$) is the stoichiometric matrix of species $i$ in reactions $V_j$. Metabolism is much faster than gene expression. The timescale ratio is $\varepsilon \ll 1$, the original time is $t$, the long time is $T = \varepsilon t$, the constant extracellular volume is $\vartheta_e$ and the cellular volume is $\tilde\vartheta_c(T, P)$. The metabolite cost of biomass is $\alpha$, the large stoichiometric coefficient in a biomass reaction $\alpha X \to P$. The limit $\varepsilon \to 0$ is taken with $\alpha \to \infty$ and $\vartheta_e \to \infty$ so that $\alpha\varepsilon$ and $\varepsilon\vartheta_e$ stay fixed. The prefactor $1/(\varepsilon\vartheta_e)$ below is then of order one, so $y$ is a slow variable. The scaled system (the *full model*) is

$$y' = -\frac{1}{\varepsilon\vartheta_e}S^y_y\tilde V_y, \qquad \varepsilon X' = S^x_y\tilde V_y + S^x_x\tilde V_x - \alpha\varepsilon S^x_p\tilde V_p, \qquad P' = S^p_p\tilde V_p,$$

Here $'$ denotes $d/dT$, and $\tilde V_y, \tilde V_x, \tilde V_p$ are the fluxes, written as slowly varying functions of $(T, y, x, P)$ and evaluated at the intracellular concentrations $x = X/\tilde\vartheta_c(T,P)$.

The *boundary-layer (fast) system* is $\dot X = S^x_y\tilde V_y + S^x_x\tilde V_x - \alpha\varepsilon S^x_p\tilde V_p$ in the original time $t$, with $T$, $y$ and $P$ held constant. The *reduced model* consists of the $y$ and $P$ equations with $X$ replaced by $q(T,y,P)$; its solution is written $(y(T,0), P(T,0))$. A solution of the full model is written $(y(T,\varepsilon), X(T,\varepsilon), P(T,\varepsilon))$. $\|\cdot\|$ is a vector norm, and $O(\varepsilon)$ means bounded by a constant times $\varepsilon$.

**Theorem.** Suppose that (Condition 1) the quasi-steady-state equation obtained by setting the right-hand side of the $X$ equation to zero at $\varepsilon = 0$ has a locally unique solution $X = q(T, y, P)$ for all admissible $T, y, P$; that (Condition 2) this solution is an exponentially stable equilibrium of the fast (boundary-layer) system, uniformly in $(T, y, P)$; and that the reduced model, obtained by substituting $X = q(T,y,P)$, has a unique solution $(y(T,0), P(T,0))$. Then there is $\varepsilon^* > 0$ such that for every $\varepsilon < \varepsilon^*$ the full model has a unique solution $(y(T,\varepsilon), X(T,\varepsilon), P(T,\varepsilon))$ on a finite time interval $0 \le T \le T^*(\varepsilon)$, and on that interval $\|y(T,\varepsilon) - y(T,0)\| + \|P(T,\varepsilon) - P(T,0)\| = O(\varepsilon)$. In addition, for every $T^{**} > 0$ there is $\varepsilon^{**} \in (0, \varepsilon^*)$ such that the fast variable satisfies $\|X(T,\varepsilon) - q(T, y(T,0), P(T,0))\| = O(\varepsilon)$ for all $T \in [T^{**}, T^*(\varepsilon)]$ and $\varepsilon < \varepsilon^{**}$: after an initial layer the metabolites track the quasi-steady state.

This justifies replacing the metabolite dynamics by the flux-balance constraint $S^x_y V_y + S^x_x V_x = \alpha\varepsilon S^x_p V_p$ inside the dynamic optimization of the enzyme production fluxes (for example time-minimal growth to a target or a discounted biomass integral).

## Proof sketch

The theorem is Tikhonov's singular perturbation theorem applied to the slow variables $(y, P)$ and the fast variables $X$. Condition 1 gives the slow manifold and Condition 2 gives its attractivity, so after an initial layer of duration $O(\varepsilon)$ the trajectory tracks the slow manifold.

## Sources

- Steffen Waldherr, Diego A. Oyarzún and Alexander Bockmayr, "Dynamic optimization of metabolic networks coupled with gene expression", *Journal of Theoretical Biology* 365 (2015), 469–485, <https://doi.org/10.1016/j.jtbi.2014.10.035>. Preprint version: arXiv:1309.4936 (2013), Theorem 1 (Section 2.2.2), <https://doi.org/10.48550/arXiv.1309.4936>.
