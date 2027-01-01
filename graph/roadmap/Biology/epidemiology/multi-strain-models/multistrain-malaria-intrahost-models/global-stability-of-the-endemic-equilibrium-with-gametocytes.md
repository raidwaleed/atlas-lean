# Global stability of the endemic equilibrium in the k-stage malaria intrahost model with gametocytes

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

Let $\mathcal R_0 > 1$, and let $P$ be an equilibrium of the extended model with all coordinates positive. Let $\bar x$ be its first coordinate.

**Stability.** Consider the solutions on $[0, \infty)$ that start in the set $S$ of the states in $\mathbb R_+^{k+3}$ with $y_j > 0$ for some $j \le k$ or $m > 0$, and measure distances $|\cdot|$ in the maximum norm. The equilibrium $P$ is called *globally asymptotically stable on $S$* when

- for every $\varepsilon > 0$ there is $\delta > 0$ such that each of these solutions $z$ with $|z(0) - P| < \delta$ satisfies $|z(t) - P| < \varepsilon$ for all $t \ge 0$, and
- each of these solutions tends to $P$ as $t \to \infty$.

**Theorem.** If

$$u\,\beta\,\varphi(\bar x) \le \alpha^*\mu_m, \qquad \alpha^* = -\max_{0 \le x \le x^*}\varphi'(x),$$

then $P$ is globally asymptotically stable on $S$.

## Remarks

For $\mathcal R_0 > 1$ there is exactly one such $P$; see [Endemic equilibrium of the k-stage malaria intrahost model with gametocytes](endemic-equilibrium-with-gametocytes.md).

The restriction on the start states is derived here.

## Depends on

- [The k-stage malaria intrahost model with gametocytes](k-stage-malaria-intrahost-model-with-gametocytes.md): the model
- [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md): the threshold $\mathcal R_0$
- [Endemic equilibrium of the k-stage malaria intrahost model with gametocytes](endemic-equilibrium-with-gametocytes.md): the equilibrium $P$

## Proof depends on

- [Global stability of the endemic equilibrium in the k-stage malaria intrahost model](global-stability-of-the-endemic-equilibrium.md): the coordinates $x, y_1, \dots, y_k, m$

## Expansion

- Source check: see whether Theorem 2.1 of the source covers the model with gametocytes, and for which start states. The statement above leaves out the start states whose only positive coordinate besides $x$ is that of the gametocytes.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
