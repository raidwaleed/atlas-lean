# Endemic equilibrium of the k-stage malaria intrahost model with gametocytes

**Model.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. The $k$-stage malaria intrahost model describes healthy red blood cells $x$, parasitized red blood cells $y_1, \dots, y_k$ in $k$ successive age classes, and free merozoites $m$ by

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m.
\end{aligned}
$$

Let $\rho, \alpha_{k+1} > 0$ and add a compartment of gametocytes $y_{k+1}$ with

$$\dot y_{k+1} = \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}.$$

A state of the extended model is $(x, y_1, \dots, y_k, m, y_{k+1})$.

Put

$$\mathcal R_0 = \frac{r\beta x^*}{\mu_m + u\beta x^*} \cdot \frac{\gamma_1 \cdots \gamma_k}{\alpha_1 \cdots \alpha_k}.$$

**Theorem.** If $\mathcal R_0 > 1$, there is exactly one equilibrium of the extended model with all coordinates $x, y_1, \dots, y_k, m, y_{k+1}$ positive.

## Remarks

At the equilibrium of the theorem

$$x = \bar x = \frac{\mu_m}{\beta\Big[r\,\dfrac{\gamma_1 \cdots \gamma_k}{\alpha_1 \cdots \alpha_k} - u\Big]},$$

as in the model without gametocytes, because $x, y_1, \dots, y_k, m$ form an equilibrium of that model; see [Healthy-cell level at the endemic equilibrium of the k-stage malaria intrahost model](healthy-cell-level-at-the-endemic-equilibrium.md). This is not part of the formal statement.

See [The k-stage malaria intrahost model with gametocytes](k-stage-malaria-intrahost-model-with-gametocytes.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions. See [Global stability of the endemic equilibrium in the k-stage malaria intrahost model with gametocytes](global-stability-of-the-endemic-equilibrium-with-gametocytes.md) for its stability. See [Endemic equilibrium of the k-stage malaria intrahost model](endemic-equilibrium-of-the-k-stage-malaria-intrahost-model.md) for the model without gametocytes.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
