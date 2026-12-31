# Existence of an optimal harvesting control

This page concerns the economic harvesting problem for the logistic grazing model. The task is to choose a spatial harvesting effort, within given bounds, that makes the profit from the harvest, minus the cost of effort, as large as possible. It asks whether a best effort exists.

**Model.** Let $\Omega \subset \mathbb{R}^N$, with $N \ge 1$, be a bounded domain (a nonempty, open, connected and bounded set) with $C^2$ boundary and outward unit normal $\eta$: near each boundary point $x$, $\Omega$ is the set where some $C^2$ function $\rho$ is negative, with $\rho(x) = 0$ and $\nabla\rho(x)$ a positive multiple of $\eta(x)$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant:

$$-\Delta u = \lambda\Big[u - \frac{u^2}{K} - c\,\frac{u^2}{1+u^2} - h(x)\,u\Big] =: \lambda f_h(u) \ \text{ in } \Omega, \qquad \frac{\partial u}{\partial \eta} + q u = 0 \ \text{ on } \partial\Omega,$$

where $1/\lambda$, with $\lambda > 0$, is the diffusion coefficient and $K, c, q > 0$. Assume $c < 2(1-H)$.

**Solutions.** Solutions are weak solutions, as in the source's (3.1). A positive solution for $h$ is a function $u \in H^1(\Omega)$ with $u > 0$ almost everywhere such that, for every $v \in H^1(\Omega)$, the product $f_h(u)\,v$ is integrable and

$$\int_\Omega \nabla u \cdot \nabla v\,dx + q \int_{\partial\Omega} u\,v\,dS = \lambda \int_\Omega f_h(u)\,v\,dx.$$

Here $\nabla$ is the weak gradient, the boundary values of $u$ and $v$ are their Sobolev traces, and $dS$ is surface area on $\partial\Omega$.

**Standing assumption.** $K^* > 0$ and $\Lambda$ are thresholds such that, whenever $K > K^*$ and $\lambda > \Lambda(K)$, every $h \in U$ has a unique positive solution $u_h$. The harvest profit, the source's (1.2), is

$$J(h) = \int_\Omega h(x)\,u_h(x)\,dx - \int_\Omega \big(B_1 + B_2 h(x)\big)h(x)\,dx,$$

with $B_1 > 0$ the unit cost of effort at low effort and $B_2 > 0$ the rate at which cost rises with effort.

**Theorem.** Let $c < 2(1-H)$, let $K^*$ and $\Lambda$ satisfy the standing assumption, and let $K > K^*$ and $\lambda > \Lambda(K)$. Then there exists $h^* \in U$ maximizing $J$ over $U$.

## Remarks

The source's claims beyond the statement above. Such thresholds exist: if $c < 2(1-H)$, there is $K^* > 0$ such that, for $K > K^*$ and all sufficiently large $\lambda$, the problem has a unique positive solution $u_h$ for every $h \in U$ (Theorem 1.1).

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024); locations in arXiv:2401.07264v1: Section 1 (the problem, $U$ and $J$), Theorem 1.1, Theorem 1.2, and (3.1) in Section 3, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
