# Global stability in the Anderson–May–Gupta malaria model

**Model.** Let $\Lambda, \mu_x, \beta, \alpha, \gamma, \mu_m > 0$, $u \ge 0$ and $r \ge 1$. The $k$-stage malaria intrahost model with $k = 1$, $\alpha_1 = \alpha$, $\gamma_1 = \gamma$ and $\varphi(x) = \Lambda - \mu_x x$ describes healthy red blood cells $x$, parasitized red blood cells $y$ and free merozoites $m$ by

$$\dot x = \Lambda - \mu_x x - \beta x m, \qquad \dot y = \beta x m - \alpha y, \qquad \dot m = r\gamma y - \mu_m m - u\beta x m.$$

Here $x^* = \Lambda/\mu_x$ and

$$\mathcal R_0 = \frac{r\beta x^*}{\mu_m + u\beta x^*} \cdot \frac{\gamma}{\alpha}.$$

Let $\mathcal R_0 > 1$, and let $P$ be an equilibrium with all coordinates positive.

**Stability.** Consider the solutions on $[0, \infty)$ that start in the set $S$ of the states in $\mathbb R_+^3$ with $y > 0$ or $m > 0$, and measure distances $|\cdot|$ in the maximum norm. The equilibrium $P$ is called *globally asymptotically stable on $S$* when

- for every $\varepsilon > 0$ there is $\delta > 0$ such that each of these solutions $z$ with $|z(0) - P| < \delta$ satisfies $|z(t) - P| < \varepsilon$ for all $t \ge 0$, and
- each of these solutions tends to $P$ as $t \to \infty$.

**Theorem.** If

$$\beta\Lambda \le \big(\sqrt r + \sqrt{r - 1}\big)^2\,\mu_x\mu_m,$$

then $P$ is globally asymptotically stable on $S$.

## Remarks

For $\mathcal R_0 > 1$ there is exactly one such $P$; see [Endemic equilibrium of the k-stage malaria intrahost model](endemic-equilibrium-of-the-k-stage-malaria-intrahost-model.md).

See [Global stability of the endemic equilibrium in the k-stage malaria intrahost model](global-stability-of-the-endemic-equilibrium.md) for the general condition. See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Proposition 2.3 (original Anderson–May–Gupta model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
