# Basic reproduction number of the k-stage malaria intrahost model

**Model.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. The $k$-stage malaria intrahost model describes healthy red blood cells $x$, parasitized red blood cells $y_1, \dots, y_k$ in $k$ successive age classes, and free merozoites $m$ by

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m.
\end{aligned}
$$

**Definition.** The *basic reproduction number* of the model is

$$\mathcal R_0 = \frac{r\beta x^*}{\mu_m + u\beta x^*} \cdot \frac{\gamma_1 \cdots \gamma_k}{\alpha_1 \cdots \alpha_k}.$$

## Remarks

The Lean definition also covers $k = 0$, where both products are $1$.

The following is not part of the definition.

- $\mathcal R_0$ is the spectral radius of the next-generation operator of the infected compartments $y_1, \dots, y_k, m$ at the disease-free equilibrium $(x^*, 0, \dots, 0)$, where the new infections are the term $\beta x m$ in the equation for $y_1$.
- When each $\alpha_j$ is $\gamma_j$ plus a mortality rate of class $j$, the factor $r\gamma_1 \cdots \gamma_k/(\alpha_1 \cdots \alpha_k)$ is the mean number of merozoites that a newly infected cell yields. When each invasion uses up the invading merozoite and no other, which gives $u = 1$, the factor $\beta x^*/(\mu_m + u\beta x^*)$ is the fraction of merozoites that invade before dying, at the level $x^*$ of healthy cells.

See [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) for the general construction. See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) for the model. See [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model](global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md) for the case $\mathcal R_0 \le 1$, and [Disease-free equilibrium above the threshold in the k-stage malaria intrahost model](disease-free-equilibrium-above-the-threshold.md) and [Endemic equilibrium of the k-stage malaria intrahost model](endemic-equilibrium-of-the-k-stage-malaria-intrahost-model.md) for the case $\mathcal R_0 > 1$.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
