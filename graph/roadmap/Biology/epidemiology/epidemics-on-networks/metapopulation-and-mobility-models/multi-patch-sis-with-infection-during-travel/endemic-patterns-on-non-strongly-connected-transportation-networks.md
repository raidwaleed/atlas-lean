# Endemic patterns on non-strongly-connected transportation networks

Consider $n \ge 2$ regions $\Omega = \{1,\dots,n\}$. In region $j$ let $N_j$ be the total population and $I_j$ the infectives, with recruitment $A_j > 0$, death rate $d_j > 0$, recovery $\delta_j \ge 0$ and contact rate $\beta_j > 0$ (standard incidence). Individuals (susceptible and infective alike) leave region $k$ for region $j$ at per-capita rate $\alpha_{jk} \ge 0$, travel for time $\tau_{jk} \ge 0$ without births or deaths, and during the journey follow SIS dynamics with contact rate $\beta^T_{jk}$ and recovery $\delta^T_{jk}$ (with $\beta^T_{jk}, \delta^T_{jk} \ge 0$ and $\beta^T_{jk} \ne \delta^T_{jk}$). With $l_j = \sum_k \alpha_{kj}$, solving the travel stage along characteristics gives the delay system

$$\dot N_j = A_j - (d_j + l_j) N_j + \sum_{k} \alpha_{jk} N_k(t - \tau_{jk}),$$

$$\dot I_j = I_j\Bigl(\beta_j - d_j - \delta_j - l_j - \beta_j \frac{I_j}{N_j}\Bigr) + \sum_k \frac{\alpha_{jk} e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} I_k(t - \tau_{jk})}{1 + \frac{e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} - 1}{\beta^T_{jk} - \delta^T_{jk}}\, \beta^T_{jk}\, \frac{I_k(t - \tau_{jk})}{N_k(t - \tau_{jk})}}.$$

Initial data are continuous histories on $[-\tau, 0]$, $\tau = \max_{j,k} \tau_{jk}$, with $N_j > 0$ and $0 \le I_j \le N_j$ for every $j$.

The next-generation matrix is

$$M = \operatorname{diag}\Bigl(\frac{\beta_j}{d_j + \delta_j + l_j}\Bigr) + \Bigl(\frac{\alpha_{jk}\, e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}}}{d_k + \delta_k + l_k}\Bigr)_{j,k}, \qquad \mathcal R_0 = \rho(M),$$

and $\max_j \beta_j/(d_j + \delta_j + l_j) \le \mathcal R_0$.

1. **Total population.** The $N$-subsystem has a unique positive equilibrium $N^+$, which is globally asymptotically stable.
2. **Strongly connected network.** If the matrix $(\alpha_{jk})$ is irreducible, then for $\mathcal R_0 \le 1$ the disease-free equilibrium $(N^+, 0)$ is globally asymptotically stable, and for $\mathcal R_0 > 1$ a unique endemic equilibrium with all $I_j^+ > 0$ is globally asymptotically stable for all initial data with $I_j(0) > 0$ for some $j$.
3. **Block classification.** In general, order regions so that $(\alpha_{jk})$ is block lower triangular with irreducible (or $1 \times 1$) diagonal blocks $1,\dots,m$, and let $\mathcal R_p$ be the spectral radius of the $p$-th diagonal block of $M$. Consider initial data with infectives present in every block at time $0$, that is, every block contains a region $j$ with $I_j(0) > 0$. Block $p$ is **endemic** (respectively **disease free**) if $(I_j(t))_{j \in \text{block } p}$ converges to a fixed strictly positive vector (respectively to $0$) for every such solution. For such initial data, block $1$ is endemic iff $\mathcal R_1 > 1$. For $p \ge 2$: if some endemic block $h < p$ has a transport connection into block $p$, then block $p$ is endemic; otherwise block $p$ is disease free iff $\mathcal R_p \le 1$.
4. **Global attractor.** The system always has an equilibrium that is globally asymptotically stable for initial data with infectives present in every block at time $0$, whose pattern of endemic and disease-free blocks is determined recursively by item 3.

## Remarks

In items 2 to 4 it is not enough that the history of the infectives is not identically zero. Take one region $j$ without inflow, as in a first block of one region with $\alpha_{jj} = 0$, with $\mathcal R_1 > 1$, and a history $I_j \ge 0$ on $[-\tau, 0]$, $\tau > 0$, that is not identically zero but has $I_j(0) = 0$. The equation of $I_j$ has no inflow term, so $I_j(t) = 0$ for all $t \ge 0$. In item 2, let $n = 2$, $\alpha_{11} = \alpha_{22} = 0$, $\alpha_{12}, \alpha_{21} > 0$, $\mathcal R_0 > 1$, $\tau_{12} = 1$ and $\tau_{21} = 0$, and let the only infectives of the history be in region $1$ before time $-1/2$. Then $I_1$ and $I_2$ vanish from time $0$ on: both are $0$ at time $0$, the inflow into region $1$ comes from $I_2$, whose history is zero, and the inflow into region $2$ at time $t$ depends on $I_1(t)$ and not on the history of $I_1$.

Infection that appears after time $0$ is enough. Derived here: in item 2 it is enough that $I_j(t_0)>0$ for some region $j$ at some time $t_0\ge0$, and in items 3 and 4 that every block $p$ with $\mathcal R_p>1$ into which no endemic block has a transport connection contains such a region, where $t_0$ may depend on the block. Indeed $\dot I_j\ge-(d_j+\delta_j+l_j)I_j$, so $I_j$ stays positive from then on, and one can start the system again at the last of these times, or at time $0$ if no block needs infection. An endemic block brings infection into every block that it feeds. A block with $\mathcal R_p\le1$ that no endemic block feeds tends to $0$, also if it never contains infectives, since its inflow tends to $0$. So infected travellers of the history who arrive after time $0$ count.

## Expansion

The total population satisfies a linear cooperative delay system with the nonsingular M-matrix $\operatorname{diag}(d_j + l_j) - (\alpha_{jk})$, giving item 1. Along $N^+$ the infective equations are asymptotically autonomous; the limit system is cooperative and strictly sublinear, so the Zhao–Jing threshold theorem gives a dichotomy, and the sign of the spectral bound of the linearisation agrees with the sign of $\mathcal R_0 - 1$ by the next-generation argument. For a reducible network, block $1$ receives no inflow, so item 2 applies to it. Assuming blocks $1,\dots,p-1$ have converged, the inflow into block $p$ converges either to zero or to a positive forcing; positive forcing makes the zero state of block $p$ impossible as a limit and the forced cooperative sublinear system has a unique positive attractor, while zero forcing reduces block $p$ to its own threshold $\mathcal R_p$. Induction over blocks gives items 3–4: an endemic block seeds every block downstream of it, so partially endemic equilibria coexist with disease-free blocks upstream. For example, a region with local reproduction number below one stays endemic if it receives immigrants from an endemic region.

## Sources

- Y. Nakata, G. Röst, "Global analysis for spread of infectious diseases via transportation networks", *Journal of Mathematical Biology* (2015), Sections 2–5 (Eqs. (2.8), (3.2), (4.1)–(4.2), Propositions 3.1–3.2, Theorems 4.2, 5.3, 5.4, Propositions 5.8, 5.10, Theorem 5.11), <https://doi.org/10.1007/s00285-014-0801-z> (PMC7080142).
