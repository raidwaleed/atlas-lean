# Healthy-cell level at the endemic equilibrium of the k-stage malaria intrahost model

**Model.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. The $k$-stage malaria intrahost model describes healthy red blood cells $x$, parasitized red blood cells $y_1, \dots, y_k$ in $k$ successive age classes, and free merozoites $m$ by

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m.
\end{aligned}
$$

**Theorem.** If $(\bar x, \bar y_1, \dots, \bar y_k, \bar m)$ is an equilibrium with all coordinates positive, then

$$\bar x = \frac{\mu_m}{\beta\Big[r\,\dfrac{\gamma_1 \cdots \gamma_k}{\alpha_1 \cdots \alpha_k} - u\Big]}.$$

In particular the bracket is positive, because $\bar x$, $\beta$ and $\mu_m$ are.

## Remarks

The source's claims beyond the statement above. When the bracket is positive, put $\mathcal T_0 = x^*/\bar x$ with the value $\bar x$ of the formula. Then $\mathcal T_0 > 1$ exactly when $\mathcal R_0 > 1$, where $\mathcal R_0$ is the basic reproduction number of the model. In the model with several strains, the strains with a positive bracket are ranked by their values of $\mathcal T_0$.

See [Endemic equilibrium of the k-stage malaria intrahost model](endemic-equilibrium-of-the-k-stage-malaria-intrahost-model.md) for existence and uniqueness of this equilibrium. See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions. See [Competitive exclusion in the multistrain malaria intrahost model](competitive-exclusion-in-the-multistrain-malaria-intrahost-model.md) for several strains.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model) and Definition 2.2 (threshold $\mathcal T_0$). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
