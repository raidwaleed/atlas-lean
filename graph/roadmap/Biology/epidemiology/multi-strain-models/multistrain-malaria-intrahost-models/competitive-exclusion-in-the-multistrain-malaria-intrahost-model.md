# Competitive exclusion in the multistrain malaria intrahost model

**Model.** Healthy red blood cells $x$ are shared by $n$ parasite strains; strain $i$ has parasitized-cell classes $y_{1,i},\dots,y_{k,i}$, gametocytes $g_i$ and merozoites $m_i$:

$$
\begin{aligned}
\dot x &= \varphi(x) - x\sum_{i=1}^n\beta_im_i,\\
\dot y_{1,i} &= \beta_ixm_i - \alpha_{1,i}y_{1,i},\qquad \dot y_{j,i} = \gamma_{j-1,i}y_{j-1,i} - \alpha_{j,i}y_{j,i}\quad(j=2,\dots,k),\\
\dot g_i &= \delta_iy_{k,i} - \mu_{g_i}g_i,\qquad \dot m_i = r_i\gamma_{k,i}y_{k,i} - \mu_{m_i}m_i - u\beta_ixm_i,
\end{aligned}
$$

with $n,k\ge1$, the parameters $\beta_i,r_i,\mu_{m_i},\alpha_{j,i},\gamma_{j,i}>0$ and $u\ge0$ as in the one-strain model, $\mu_{g_i}>0$, $\delta_i\ge0$, and $\varphi$ as in the one-strain model (unique stable RBC level $x^*$). Stability is meant for start states in the nonnegative orthant. For each strain let

$$
\mathcal R_0^i = \frac{r_i\beta_ix^*}{\mu_{m_i}+u\beta_ix^*}\,\frac{\gamma_{1,i}\cdots\gamma_{k,i}}{\alpha_{1,i}\cdots\alpha_{k,i}},\qquad
\bar x_i = \frac{\mu_{m_i}}{\beta_i\Big[r_i\frac{\gamma_{1,i}\cdots\gamma_{k,i}}{\alpha_{1,i}\cdots\alpha_{k,i}}-u\Big]},\qquad \mathcal T_0^i = \frac{\beta_i x^*}{\mu_{m_i}}\Big[r_i\frac{\gamma_{1,i}\cdots\gamma_{k,i}}{\alpha_{1,i}\cdots\alpha_{k,i}}-u\Big],
$$

and $\mathcal R_0=\max_i\mathcal R_0^i$. The level $\bar x_i$ is used only when the bracket is positive; then $\mathcal T_0^i = x^*/\bar x_i$. One has $\mathcal T_0^i > 1$ exactly when $\mathcal R_0^i > 1$.

**Theorem (competitive exclusion).**

1. The disease-free equilibrium is globally asymptotically stable iff $\mathcal R_0\le 1$.
2. If $\mathcal R_0>1$ it is unstable, and every strain with $\mathcal R_0^i>1$ has a single-strain endemic equilibrium with $x=\bar x_i$ and all other strains absent.
3. Assume $\mathcal R_0>1$ and the generic condition $\mathcal T_0^i\ne\mathcal T_0^j$ for $i\ne j$, and index strains so that $\mathcal T_0^1>\mathcal T_0^2\ge\dots\ge\mathcal T_0^n$. Then the endemic equilibrium of strain 1 is asymptotically stable if it is so in the model with strain 1 alone, and the other single-strain endemic equilibria are unstable. If moreover $u\beta_1\varphi(\bar x_1)\le\mu_{m_1}\alpha^*$ with $\alpha^*=-\max_{[0,x^*]}\varphi'$, the strain-1 equilibrium is globally asymptotically stable on the set of the states in the nonnegative orthant with $m_1>0$ or $y_{j,1}>0$ for some $j$: the strain that drives healthy red blood cells lowest wins and all others go extinct.

The signs of $\mu_{g_i}$ and $\delta_i$ are assumed here. The condition for the asymptotic stability in item 3, the set of start states there, $\mathcal T_0^i$ for the strains whose bracket is not positive, and in the Expansion the conditions and the statement on the healthy-cell level are derived here.

## Expansion

A strain whose bracket is not positive dies out. Each other strain $i$ can persist only if the healthy-cell level does not stay below its break-even density $\bar x_i$ by a fixed amount. So, in the situation of item 3 and for the start states there, the strain with the smallest $\bar x_i$ (largest $\mathcal T_0^i$, the "most virulent" one) depletes the shared resource below the threshold of every competitor that has one, as in chemostat competition: the healthy-cell level comes below it again and again, and it stays below it from some time on whenever the solution tends to the endemic equilibrium of strain 1, for instance under the condition for the global stability in item 3. The proof combines the one-strain Volterra function for strain 1 with linear functions $\beta_ix^*\langle e_{i,\omega},(-A_i)^{-1}z_i\rangle$ for the others: using $\mathcal T_0^1\bar x_1=x^*$, the derivative of $V=\mathcal T_0^1V_{EE}(x,z_1)+a\sum_{i\ge2}V_{DFE}(z_i)$ is $\mathcal T_0^1\Phi(x,z_1)+a\sum_{i\ge2}\beta_ix\,m_i(\mathcal T_0^i-\mathcal T_0^1)$. Under the condition of item 3 it is at most $0$ while $0<x\le x^*$, which for the start states of item 3 holds from some time on, and LaSalle's principle concludes. In the nongeneric case of ties for the largest $\mathcal T_0^i$, when it exceeds $1$, a continuum of endemic equilibria with the same $x$ appears; they are stable if $u\beta_i\varphi(\bar x_i)\le\mu_{m_i}\alpha^*$ for every tied strain $i$.

## Depends on

- [The k-stage malaria intrahost model](k-stage-malaria-intrahost-model.md): the production $\varphi$ and the model of a single strain

## Proof depends on

- [Global stability of the disease-free equilibrium in the k-stage malaria intrahost model](global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md): the linear functions for the strains that die out
- [Global stability of the endemic equilibrium in the k-stage malaria intrahost model](global-stability-of-the-endemic-equilibrium.md): the function $V_{EE}$ for strain 1

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 3.1 (Section 3, $n$ strains with $k$ classes) and the remarks following it. Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; locators above refer to the arXiv version.
