# The k-stage malaria intrahost model with gametocytes

**Definition.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. Let $\rho, \alpha_{k+1} > 0$. The *$k$-stage malaria intrahost model with gametocytes* is the system of ordinary differential equations

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m,\\
\dot y_{k+1} &= \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}
\end{aligned}
$$

for a state $(x, y_1, \dots, y_k, m, y_{k+1}) \in \mathbb R^{k+3}$. Here $x$ stands for healthy red blood cells, $y_1, \dots, y_k$ for parasitized red blood cells in $k$ successive age classes, $m$ for free merozoites and $y_{k+1}$ for gametocytes. The gametocytes are fed by the last class of parasitized cells at the rate $\rho\gamma_k y_k$ and are removed at the rate $\alpha_{k+1} y_{k+1}$.

## Remarks

The Lean definition takes any real $\rho$ and $\alpha_{k+1}$.

The disease-free equilibrium of the extended model is $(x^*, 0, \dots, 0)$, and its basic reproduction number is that of the $k$-stage malaria intrahost model.

The gametocytes do not feed back: $x, y_1, \dots, y_k, m$ solve the $k$-stage malaria intrahost model by themselves. This is not part of the definition.

See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) for the meaning of the other parameters, and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for $\mathcal R_0$. See [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model with gametocytes](global-stability-of-the-disease-free-equilibrium-with-gametocytes.md), [Disease-free equilibrium above the threshold in the k-stage malaria intrahost model with gametocytes](disease-free-equilibrium-above-the-threshold-with-gametocytes.md), [Endemic equilibrium of the k-stage malaria intrahost model with gametocytes](endemic-equilibrium-with-gametocytes.md) and [Global stability of the endemic equilibrium in the k-stage malaria intrahost model with gametocytes](global-stability-of-the-endemic-equilibrium-with-gametocytes.md) for its equilibria.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (global stability of the one-strain $k$-stage model), Definition 2.2 (threshold $\mathcal T_0$), Proposition 2.3 (original Anderson–May–Gupta model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
