# Global stability of the endemic equilibrium in the k-stage malaria intrahost model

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

Let $\mathcal R_0 > 1$, and let $P = (\bar x, \bar y_1, \dots, \bar y_k, \bar m)$ be an equilibrium with all coordinates positive.

**Stability.** Consider the solutions on $[0, \infty)$ that start in the set $S$ of the states in $\mathbb R_+^{k+2}$ with $y_j > 0$ for some $j$ or $m > 0$, and measure distances $|\cdot|$ in the maximum norm. The equilibrium $P$ is called *globally asymptotically stable on $S$* when

- for every $\varepsilon > 0$ there is $\delta > 0$ such that each of these solutions $z$ with $|z(0) - P| < \delta$ satisfies $|z(t) - P| < \varepsilon$ for all $t \ge 0$, and
- each of these solutions tends to $P$ as $t \to \infty$.

**Theorem.** If

$$u\,\beta\,\varphi(\bar x) \le \alpha^*\mu_m, \qquad \alpha^* = -\max_{0 \le x \le x^*}\varphi'(x),$$

then $P$ is globally asymptotically stable on $S$.

## Remarks

For $\mathcal R_0 > 1$ there is exactly one such $P$; see [Endemic equilibrium of the k-stage malaria intrahost model](endemic-equilibrium-of-the-k-stage-malaria-intrahost-model.md). The set $S$ is $\mathbb R_+^{k+2}$ without the $x$-axis.

The following is not part of the formal statement.

- When $u = 0$ and $\varphi$ is nonincreasing on $[0, x^*]$, the condition of the theorem holds automatically.
- Published malaria parameter values satisfy the condition of the theorem (not read; unverified).

See [Healthy-cell level at the endemic equilibrium of the k-stage malaria intrahost model](healthy-cell-level-at-the-endemic-equilibrium.md) for the level $\bar x$. See [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md) and [Basic reproduction number of the k-stage malaria intrahost model](basic-reproduction-number-of-the-k-stage-malaria-intrahost-model.md) for the definitions. See [Global stability of the endemic equilibrium in the k-stage malaria intrahost model with gametocytes](global-stability-of-the-endemic-equilibrium-with-gametocytes.md) for the extended model, and [Global stability in the Anderson–May–Gupta malaria model](global-stability-in-the-anderson-may-gupta-malaria-model.md) for another condition in a classical special case.

## Proof sketch

(outline; not compared with the source's proof)

Writing $z=(y_1,\dots,y_k,m)$, the parasite dynamics is $\dot z=\beta x\,z_{k+1}e_1 + A_0z - u\beta x\,z_{k+1}e_{k+1}$ with a stable Metzler matrix $A_0$. For $\mathcal R_0>1$ a Volterra-type function $a(x-\bar x\ln x)+\sum_i b_i(z_i-\bar z_i\ln z_i)$, with weights built from $A_0$, works under the condition $u\beta\varphi(\bar x)\le\alpha^*\mu_m$.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1 (the one-strain $k$-stage model). Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
