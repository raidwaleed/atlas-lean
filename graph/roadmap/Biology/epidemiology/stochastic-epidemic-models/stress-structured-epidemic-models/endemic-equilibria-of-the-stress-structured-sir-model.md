# Endemic equilibria of the stress-structured SIR model

In the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\Lambda,\mu,\beta_N>0$ and $\alpha,\beta_S,\gamma_N,\gamma_S,d_N,d_S\ge 0$. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$,

$$S_N^0=\frac{\Lambda}{\alpha+\mu},\qquad S_S^0=\frac{\alpha\Lambda}{\mu(\alpha+\mu)},\qquad \mathcal R_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S}.$$

A state $(S_N,S_S,I_N,I_S,R)$ is called an *endemic equilibrium* when its five coordinates are nonnegative, the right-hand sides of the five equations vanish at it, and $I_N+I_S>0$.

- If $\mathcal R_0\le 1$, there is no endemic equilibrium.
- If $\mathcal R_0>1$, there is exactly one endemic equilibrium.

See [Basic reproduction number of the stress-structured SIR model](basic-reproduction-number-of-the-stress-structured-sir-model.md) for $\mathcal R_0$ as the spectral radius of a next-generation matrix, and [Stability of the disease-free equilibrium of the stress-structured SIR model](stability-of-the-disease-free-equilibrium-of-the-stress-structured-sir-model.md) for the cases $\mathcal R_0<1$ and $\mathcal R_0>1$. See [Forward bifurcation of the stress-structured SIR model](forward-bifurcation-of-the-stress-structured-sir-model.md) for the endemic equilibrium near $\mathcal R_0=1$.

## Remarks

The source's claims beyond the statement above. Both items also hold if $\beta_N=0$ or $\Lambda=0$.

## Proof sketch

At an endemic equilibrium the force of infection $\lambda=\beta_NI_N+\beta_SI_S$ is positive, since $\lambda=0$ would give $\nu_NI_N=\nu_SI_S=0$. The equations then give

$$S_N=\frac{\Lambda}{\alpha+\lambda+\mu},\qquad S_S=\frac{\alpha S_N}{\lambda+\mu},\qquad I_j=\frac{\lambda S_j}{\nu_j}\ (j\in\{N,S\}),\qquad R=\frac{\gamma_NI_N+\gamma_SI_S}{\mu}.$$

Inserting $I_N$ and $I_S$ into the definition of $\lambda$ and dividing by $\lambda$ gives $g(\lambda)=1$ with

$$g(\lambda)=\frac{\beta_N\Lambda}{\nu_N(\alpha+\lambda+\mu)}+\frac{\beta_S\alpha\Lambda}{\nu_S(\alpha+\lambda+\mu)(\lambda+\mu)},$$

and conversely every $\lambda>0$ with $g(\lambda)=1$ gives an endemic equilibrium. The function $g$ is continuous and nonincreasing on $[0,\infty)$, and strictly decreasing if $\mathcal R_0>0$. It tends to $0$ at infinity, and $g(0)=\mathcal R_0$. So $g(\lambda)=1$ has no solution $\lambda>0$ if $\mathcal R_0\le 1$ and exactly one if $\mathcal R_0>1$.

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Proposition 3, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
