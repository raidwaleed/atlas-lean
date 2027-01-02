# The k-stage malaria intrahost model

**Definition.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. The *$k$-stage malaria intrahost model* with these parameters is the system of ordinary differential equations

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m
\end{aligned}
$$

for a state $(x, y_1, \dots, y_k, m) \in \mathbb R^{k+2}$. Here $x$ stands for healthy red blood cells, $y_1, \dots, y_k$ for parasitized red blood cells in $k$ successive age classes, and $m$ for free merozoites. The rate $\beta$ is the infection rate, $r$ the number of merozoites that a bursting cell releases, $u$ the mean number of merozoites lost per invasion, $\mu_m$ the death rate of free merozoites, $\alpha_j$ the exit rate and $\gamma_j$ the passage rate of class $j$, and $\varphi$ the net production of healthy red blood cells, with the homeostatic level $x^*$.

## Remarks

The Lean definition also covers $k = 0$, with the states $(x, m)$ and $\dot m = (1 - u)\beta x m - \mu_m m$.

The state $(x^*, 0, \dots, 0)$ is called the *disease-free equilibrium*, and an equilibrium with all coordinates positive is called *endemic*.

The following is not part of the definition.

- If healthy cells are produced at a rate $f(x) \ge 0$ and each of them dies at a constant rate $\mu_x > 0$, then their net production is $\varphi(x) = f(x) - \mu_x x$ for $x \ge 0$.
- When $\alpha_j$ is $\gamma_j$ plus a mortality rate of class $j$, the quotient $\gamma_j/\alpha_j$ is the probability of passing class $j$. No assumption such as $\alpha_j > \gamma_j$ is made; the source points this out in its Remark 1.

See [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the threshold parameter $\mathcal R_0$. See [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model](global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md) and [Global stability of the endemic equilibrium in the k-stage malaria intrahost model](global-stability-of-the-endemic-equilibrium.md) for the long-term behaviour. See [The k-stage malaria intrahost model with gametocytes](k-stage-malaria-intrahost-model-with-gametocytes.md) for an extension, and [Competitive exclusion in the multistrain malaria intrahost model](competitive-exclusion-in-the-multistrain-malaria-intrahost-model.md) for several strains.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (global stability of the one-strain $k$-stage model), Definition 2.2 (threshold $\mathcal T_0$), Proposition 2.3 (original Anderson–May–Gupta model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
