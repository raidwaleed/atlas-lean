# Forward bifurcation of the stress-structured SIR model

In the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\Lambda,\mu>0$ and $\alpha,\beta_N,\beta_S,\gamma_N,\gamma_S,d_N,d_S\ge 0$. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$, $S_N^0=\Lambda/(\alpha+\mu)$ and $S_S^0=\alpha\Lambda/(\mu(\alpha+\mu))$, and suppose that

$$\rho_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S}>0 .$$

For $s>0$ let $M_s$ be the model with the transmission rates $s\beta_N$ and $s\beta_S$ in place of $\beta_N$ and $\beta_S$. Its basic reproduction number is $\mathcal R_0=s\rho_0$, and its disease-free equilibrium $x_0=(S_N^0,S_S^0,0,0,0)$ does not depend on $s$. An endemic equilibrium is an equilibrium with nonnegative coordinates and $I_N+I_S>0$. Then the family $(M_s)$ has a forward transcritical bifurcation at $\mathcal R_0=1$, in the following sense.

1. If $\mathcal R_0\le 1$, then $M_s$ has no endemic equilibrium, so there is no backward bifurcation. If $\mathcal R_0>1$, then $M_s$ has exactly one endemic equilibrium $x^\ast(s)$. It depends continuously on $s$, and $x^\ast(s)\to x_0$ as $\mathcal R_0\to 1$ from above.
2. There are $\eta>0$ and infinitely differentiable functions $s(\lambda)>0$ and $x(\lambda)\in\mathbb R^5$ of $\lambda\in(-\eta,\eta)$ with $s(0)=1/\rho_0$, $s'(0)>0$ and $x(0)=x_0$, such that $x(\lambda)$ is an equilibrium of $M_{s(\lambda)}$ with force of infection $\lambda$. For $0<|\lambda|<\eta$ it is the only equilibrium with force of infection $\lambda$ of any of the models $M_s$. Its coordinates are nonnegative if $\lambda\ge 0$, and $I_N<0$ if $\lambda<0$.
3. For solutions whose initial state has nonnegative coordinates, $x_0$ is stable and attracts every solution if $\mathcal R_0<1$, and it is unstable if $\mathcal R_0>1$. If $\mathcal R_0>1$ is close enough to $1$, then $x^\ast(s)$ is locally asymptotically stable.

See [Endemic equilibria of the stress-structured SIR model](endemic-equilibria-of-the-stress-structured-sir-model.md) for the number of endemic equilibria when $\beta_N>0$, and [Stability of the disease-free equilibrium of the stress-structured SIR model](stability-of-the-disease-free-equilibrium-of-the-stress-structured-sir-model.md) for the first sentence of item 3.

## Remarks

The system also undergoes a forward transcritical bifurcation at $\mathcal R_0=1$ along every other smooth family of parameters on which $\mathcal R_0$ passes through $1$ with nonzero derivative. Let the nine parameters be smooth functions of a real number $\tau$ near $0$, with values in the range above, such that $\mathcal R_0=1$ and $d\mathcal R_0/d\tau\ne 0$ at $\tau=0$. Then for small $\tau\ne 0$ there is exactly one equilibrium near the disease-free one and different from it. It depends smoothly on $\tau$ and tends to the disease-free equilibrium as $\tau\to 0$, and its force of infection $\lambda(\tau)$ has the sign of $\mathcal R_0-1$. If $\mathcal R_0>1$, it is the endemic equilibrium, and it is locally asymptotically stable for small $\tau$. This is derived here: as in the proof sketch, the equilibria with small force of infection $\lambda\ne 0$ are given by an equation $g_\tau(\lambda)=1$ with $g_\tau(0)=\mathcal R_0$ and $g_\tau'<0$, and the implicit function theorem gives $\lambda(\tau)$; the argument for the last sentence of item 3 applies to $\lambda(\tau)>0$ for small $\tau$, since the eigenvalues depend continuously on the parameters.

## Proof sketch

Let $\lambda\ne 0$ with $\lambda+\mu>0$. The equations for an equilibrium of $M_s$ with force of infection $\lambda$ give $S_N=\Lambda/(\alpha+\lambda+\mu)$, $S_S=\alpha S_N/(\lambda+\mu)$, $I_j=\lambda S_j/\nu_j$ and $R=(\gamma_NI_N+\gamma_SI_S)/\mu$, and the definition of the force of infection becomes $s\,g(\lambda)=1$ with

$$g(\lambda)=\frac{\beta_N\Lambda}{\nu_N(\alpha+\lambda+\mu)}+\frac{\beta_S\alpha\Lambda}{\nu_S(\alpha+\lambda+\mu)(\lambda+\mu)} .$$

The function $g$ is smooth and positive on $(-\mu,\infty)$ with $g'<0$, it tends to $0$ at infinity, and $g(0)=\rho_0$. Conversely, every $\lambda\ne 0$ with $\lambda>-\mu$ and $s\,g(\lambda)=1$ gives an equilibrium by these formulas. An endemic equilibrium has $\lambda>0$, since $\lambda\ge 0$ and $\lambda=0$ gives $I_N=I_S=0$. So it exists if and only if $s\rho_0>1$, and then $\lambda$ is the unique solution of $g(\lambda)=1/s$, which depends continuously on $s$ and tends to $0$ as $s\to 1/\rho_0$ from above. The coordinates are continuous in $\lambda$ and tend to those of $x_0$ as $\lambda\to 0$. This gives item 1. Item 2 follows with $s(\lambda)=1/g(\lambda)$ and $s'(0)=-g'(0)/\rho_0^2>0$.

For the last sentence of item 3, the equation for $R$ gives the linearization the eigenvalue $-\mu$, and what remains is the matrix $J$ of the linearized equations for $S_N,S_S,I_N,I_S$. At $x_0$ it is block triangular with the eigenvalues $-(\alpha+\mu)$ and $-\mu$ and those of the block for $I_N,I_S$. For $s=1/\rho_0$ put $r_N=s\beta_NS_N^0/\nu_N$ and $r_S=s\beta_SS_S^0/\nu_S$, so that $r_N+r_S=1$. Then this block has the determinant $\nu_N\nu_S(1-s\rho_0)=0$ and the trace $-(r_S\nu_N+r_N\nu_S)<0$. So $J$ has the simple eigenvalue $0$ and three negative eigenvalues. At the equilibrium $x(\lambda)$ with $\lambda>0$ the matrix $J$ is a triangular matrix plus a matrix of rank one, and its determinant is

$$(\alpha+\lambda+\mu)(\lambda+\mu)\,\nu_N\nu_S\,s(\lambda)\,\lambda\,\big(-g'(\lambda)\big)>0 .$$

For small $\lambda>0$ three of its eigenvalues are close to the three negative ones, and their product is negative. The fourth is real and close to $0$. Since the product of all four is positive, the fourth is negative.

## Expansion

Check with the source which parameter its Proposition 3 varies and in which sense it speaks of a forward transcritical bifurcation, and adapt the family $(M_s)$ to it if it differs.

## Depends on

- [Stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md) for the equations
- [Basic reproduction number of the stress-structured SIR model](basic-reproduction-number-of-the-stress-structured-sir-model.md)
- [Disease-free equilibrium of the stress-structured SIR model](disease-free-equilibrium-of-the-stress-structured-sir-model.md)

## Proof depends on

- [Stability of the disease-free equilibrium of the stress-structured SIR model](stability-of-the-disease-free-equilibrium-of-the-stress-structured-sir-model.md) for the first sentence of item 3

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Proposition 3, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).

The family $(M_s)$ with one factor for both transmission rates is chosen here, since this factor moves $\mathcal R_0$ through $1$ and leaves the disease-free equilibrium unchanged. The continuity and the limit of $x^\ast(s)$ in item 1, the curve in item 2, the last sentence of item 3, the remark on other families of parameters and the proof sketch are derived here.
