# Source–sink dichotomy for natal dispersal models

**Model.** Finitely many patches $i$ with real densities (or occupancy frequencies) $u_i$, a real matrix $(d_{ij})$ and real functions $f_i, s_i, m_i \colon \mathbb{R} \to \mathbb{R}$. Individuals disperse only right after birth (natal dispersal):

$$
\Delta u_i = s_i(u_i) \sum_j d_{ij} f_j(u_j) u_j - m_i(u_i) u_i,
$$

with $\Delta u_i = du_i/dt$ in continuous time and $\Delta u_i = u_i(t+1) - u_i(t)$ in discrete time, so that in both times $u^*$ is an equilibrium exactly when the right-hand side vanishes at $u^*$ for every $i$. Here $f_j$ is fecundity, $d_{ij}$ the fraction of offspring from patch $j$ that settle in patch $i$, $s_i$ settlement survival and $m_i$ mortality. The patch fitness is

$$
g_i(x) = \frac{s_i(x) f_i(x)}{m_i(x)},
$$

(if $f_i(x), s_i(x) \ge 0$ and $m_i(x) > 0$, as under (A2) below, and $m_i(x) \le 1$ in discrete time, the lifetime number of surviving offspring of a non-disperser at fixed density $x$), with division by $0$ read as $0$, so that $g_i(x) = 0$ when $m_i(x) = 0$.

**Theorem (dichotomy).**

1. Suppose that every column of $(d_{ij})$ sums to $1$: $\sum_i d_{ij} = 1$ for every $j$. Let $u^*$ be an equilibrium with $u_i^* > 0$, $s_i(u_i^*) \ge 0$ and $m_i(u_i^*) > 0$ for every $i$. Then either $g_i(u_i^*) = 1$ for every $i$ (every individual exactly replaces itself), or there are patches $i, j$ with $g_i(u_i^*) < 1$ and $g_j(u_j^*) > 1$ (some patches act as local sources and others as local sinks at equilibrium).
2. Let $u^*$ satisfy $g_i(u_i^*) = 1$ for every $i$. Then $u^*$ is an equilibrium if and only if the *ideal free* balance condition $\sum_j d_{ij} f_j(u_j^*) u_j^* = f_i(u_i^*) u_i^*$ holds for every $i$, i.e. each patch receives as many offspring as it produces.

## Remarks

**The source's claims beyond the statement above.** Cantrell, Cosner, Lou and Schreiber work on the state space $\mathbb{S}^n$, where $\mathbb{S} = \mathbb{R}_+$ for population densities and $\mathbb{S} = [0,1]$ for occupancy frequencies (arXiv:1608.08314v2, Section 2.1), under the assumptions

- (A1) The matrix $(d_{ij})$ is nonnegative and column stochastic; it is irreducible in continuous time and primitive in discrete time.
- (A2) On $\mathbb{S}$ the functions $f_i, s_i, m_i$ are continuous and positive, $f_i$ and $s_i$ are non-increasing, and $m_i$ is non-decreasing.
- (A3) The map $u_i \mapsto u_i f_i(u_i)$ is strictly increasing. In discrete time a stronger condition is required for every $i$: $\partial_{u_i}[s_i(u_i) d_{ii} f_i(u_i) u_i + (1 - m_i(u_i)) u_i] > 0$ on $\mathbb{S}$. The display in the source omits the factor $u_i$ in the first term, which its Theorem 4 and its proof include.
- (A4) The fitness $g_i$ is strictly decreasing on $\mathbb{S}$, with $\lim_{u_i \to \infty} g_i(u_i) < 1$ for densities and $g_i(1) < 1$ for frequencies.

Patch $i$ is called a *source patch* if $g_i(0) > 1$ (individuals there replace themselves) and a *sink patch* if $g_i(0) \le 1$ (they replace themselves at best).

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1.

Theorem 1 of the source is item 1 for every positive equilibrium of its equation (2.1), under (A1)–(A4).

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.2, Theorem 1.

If all patches are source patches, every patch $i$ has exactly one $u_i^* > 0$ with $g_i(u_i^*) = 1$, its *carrying capacity*. Lemma 3.1 of the source is item 2 for this $u^*$, the ideal free distribution, under the assumption that $g_i(0) > 1$ for every $i$.

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 3.1, Lemma 3.1.

## Proof sketch

At equilibrium, dividing patch $i$'s equation by $m_i(u_i^*) u_i^*$ gives $\sum_j d_{ij} f_j u_j^* = f_i u_i^* / g_i(u_i^*)$. Summing over $i$ and using column-stochasticity, total offspring produced equals total offspring settled, so $\sum_i f_i u_i^* (1/g_i(u_i^*) - 1) = 0$; hence either every $g_i = 1$ or the $g_i - 1$ take both signs. The Mouquet–Loreau metapopulation model, $\dot u_i = (1 - u_i) \sum_j d_{ij} b_j u_j - m_i u_i$, is the case $s_i = 1 - u_i$, $f_i = b_i$, $g_i = b_i(1 - u_i)/m_i$.

This uses that every $f_i(u_i^*)$ and $s_i(u_i^*)$ is positive, as under assumption (A2) (Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1).

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314v2 (2016): Section 2 (the model (2.1), assumptions (A1)–(A4), the patch fitness (2.2), the Mouquet–Loreau model in Section 2.1.1, Theorem 1 in Section 2.2) and Section 3.1 (Lemma 3.1, characterizing $u^*$ as an equilibrium by the ideal free condition). <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
