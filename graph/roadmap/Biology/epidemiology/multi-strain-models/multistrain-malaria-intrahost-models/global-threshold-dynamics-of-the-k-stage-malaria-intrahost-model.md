# Global stability of the disease-free equilibrium in the k-stage malaria intrahost model

**Model.** Let $k \ge 1$, let $\beta, r, \mu_m, \alpha_1, \dots, \alpha_k, \gamma_1, \dots, \gamma_k > 0$ and $u \ge 0$, and let $\varphi : \mathbb R \to \mathbb R$ be continuously differentiable with a level $x^* > 0$ such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$. The $k$-stage malaria intrahost model describes healthy red blood cells $x$, parasitized red blood cells $y_1, \dots, y_k$ in $k$ successive age classes, and free merozoites $m$ by

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta x m,\\
\dot y_1 &= \beta x m - \alpha_1 y_1, \qquad \dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),\\
\dot m &= r\gamma_k y_k - \mu_m m - u\beta x m.
\end{aligned}
$$

Put

$$\mathcal R_0 = \frac{r\beta x^*}{\mu_m + u\beta x^*} \cdot \frac{\gamma_1 \cdots \gamma_k}{\alpha_1 \cdots \alpha_k}.$$

Let $P_0 = (x^*, 0, \dots, 0)$ be the disease-free equilibrium.

**Stability.** Consider the solutions on $[0, \infty)$ that start in the nonnegative orthant $\mathbb R_+^{k+2}$, and measure distances $|\cdot|$ in the maximum norm. The equilibrium $P_0$ is called *globally asymptotically stable on $\mathbb R_+^{k+2}$* when

- for every $\varepsilon > 0$ there is $\delta > 0$ such that each of these solutions $z$ with $|z(0) - P_0| < \delta$ satisfies $|z(t) - P_0| < \varepsilon$ for all $t \ge 0$, and
- each of these solutions tends to $P_0$ as $t \to \infty$.

**Theorem.** If $\mathcal R_0 \le 1$, then $P_0$ is globally asymptotically stable on $\mathbb R_+^{k+2}$.

## Remarks

The source's claims beyond the statement above. The converse holds too: if $P_0$ is globally asymptotically stable on $\mathbb R_+^{k+2}$, then $\mathcal R_0 \le 1$.

See [Necessary condition for global stability of the disease-free equilibrium in the k-stage malaria intrahost model](necessary-condition-for-global-stability-of-the-disease-free-equilibrium.md) for the converse. See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions. See [Disease-free equilibrium above the threshold in the k-stage malaria intrahost model](disease-free-equilibrium-above-the-threshold.md) for the case $\mathcal R_0 > 1$, and [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model with gametocytes](global-stability-of-the-disease-free-equilibrium-with-gametocytes.md) for the extended model.

## Proof sketch

(outline; not compared with the source's proof)

Writing $z=(y_1,\dots,y_k,m)$, the parasite dynamics is $\dot z=\beta x\,z_{k+1}e_1 + A_0z - u\beta x\,z_{k+1}e_{k+1}$ with a stable Metzler matrix $A_0$. For $\mathcal R_0\le1$ the linear Lyapunov function $\beta x^*\langle e_{k+1},(-A_0)^{-1}z\rangle$ plus the Volterra term $x-x^*\ln x$ has nonpositive derivative.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (global stability of the one-strain $k$-stage model), Definition 2.2 (threshold $\mathcal T_0$), Proposition 2.3 (original Anderson–May–Gupta model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
