# Global stability of the disease-free equilibrium in the k-stage malaria intrahost model with gametocytes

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

Let $P_0 = (x^*, 0, \dots, 0)$ be the disease-free equilibrium of the extended model.

**Stability.** Consider the solutions on $[0, \infty)$ that start in the nonnegative orthant $\mathbb R_+^{k+3}$, and measure distances $|\cdot|$ in the maximum norm. The equilibrium $P_0$ is called *globally asymptotically stable on $\mathbb R_+^{k+3}$* when

- for every $\varepsilon > 0$ there is $\delta > 0$ such that each of these solutions $z$ with $|z(0) - P_0| < \delta$ satisfies $|z(t) - P_0| < \varepsilon$ for all $t \ge 0$, and
- each of these solutions tends to $P_0$ as $t \to \infty$.

**Theorem.** If $\mathcal R_0 \le 1$, then $P_0$ is globally asymptotically stable on $\mathbb R_+^{k+3}$.

## Remarks

The converse holds too: if $P_0$ is globally asymptotically stable on $\mathbb R_+^{k+3}$, then $\mathcal R_0 \le 1$, because for $\mathcal R_0 > 1$ the constant solution at the equilibrium with all coordinates positive does not tend to $P_0$. This is not part of the formal statement.

See [The k-stage malaria intrahost model with gametocytes](k-stage-malaria-intrahost-model-with-gametocytes.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions. See [Endemic equilibrium of the k-stage malaria intrahost model with gametocytes](endemic-equilibrium-with-gametocytes.md) for the equilibrium with all coordinates positive. See [Disease-free equilibrium above the threshold in the k-stage malaria intrahost model with gametocytes](disease-free-equilibrium-above-the-threshold-with-gametocytes.md) for the case $\mathcal R_0 > 1$.

## Related results

The statement can be derived from [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model](global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md).

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
