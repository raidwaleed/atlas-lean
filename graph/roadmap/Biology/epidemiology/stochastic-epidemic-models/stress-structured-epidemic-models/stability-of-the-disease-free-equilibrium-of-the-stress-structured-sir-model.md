# Stability of the disease-free equilibrium of the stress-structured SIR model

In the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\Lambda,\mu>0$ and $\alpha,\beta_N,\beta_S,\gamma_N,\gamma_S,d_N,d_S\ge 0$. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$,

$$S_N^0=\frac{\Lambda}{\alpha+\mu},\qquad S_S^0=\frac{\alpha\Lambda}{\mu(\alpha+\mu)},\qquad \mathcal R_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S},$$

and let $x_0=(S_N^0,S_S^0,0,0,0)$ be the [disease-free equilibrium](disease-free-equilibrium-of-the-stress-structured-sir-model.md). Let $\lVert\cdot\rVert$ be the maximum norm on $\mathbb R^5$. A *solution* is here a function $x:\mathbb R\to\mathbb R^5$ that is differentiable at every $t\ge 0$, whose derivative there is the right-hand side of the model at $x(t)$, and whose initial state $x(0)$ has nonnegative coordinates.

1. If $\mathcal R_0<1$, then $x_0$ is stable and attracts every solution: for every $\varepsilon>0$ there is $r>0$ such that every solution with $\lVert x(0)-x_0\rVert<r$ satisfies $\lVert x(t)-x_0\rVert<\varepsilon$ for all $t\ge 0$, and every solution satisfies $x(t)\to x_0$ as $t\to\infty$.
2. If $\mathcal R_0>1$, then $x_0$ is unstable: there is $\varepsilon>0$ such that for every $r>0$ some solution with $\lVert x(0)-x_0\rVert<r$ satisfies $\lVert x(t)-x_0\rVert\ge\varepsilon$ for some $t\ge 0$.

See [Endemic equilibria of the stress-structured SIR model](endemic-equilibria-of-the-stress-structured-sir-model.md) for the endemic equilibrium when $\beta_N>0$ and $\mathcal R_0>1$.

## Remarks

The source's claims beyond the statement above. If $\Lambda=0$, then $\mathcal R_0=0$ and $x_0=0$, and item 1 holds as well.

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Proposition 3, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
