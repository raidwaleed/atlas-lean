# Stress-structured SIR model

Hosts, for example fish in aquaculture, are susceptible in a normal state (number $S_N$) or a stressed state (number $S_S$). They enter in the normal state at rate $\Lambda$, become stressed at a constant rate $\alpha$, which is driven by water quality, and die at rate $\mu$. Infected hosts (numbers $I_N$ and $I_S$) keep the physiological state in which they were infected. The two states can differ in their transmission rates $\beta_N,\beta_S$, recovery rates $\gamma_N,\gamma_S$ and disease mortality rates $d_N,d_S$. The number of recovered hosts is $R$.

Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$. The *stress-structured SIR model* is the system of ordinary differential equations for $(S_N,S_S,I_N,I_S,R)\in\mathbb R^5$

$$\begin{aligned}\dot S_N&=\Lambda-(\alpha+\lambda+\mu)S_N,&\dot S_S&=\alpha S_N-(\lambda+\mu)S_S,\\ \dot I_N&=\lambda S_N-\nu_NI_N,&\dot I_S&=\lambda S_S-\nu_SI_S,\\ \dot R&=\gamma_NI_N+\gamma_SI_S-\mu R,\end{aligned}$$

where $\lambda=\beta_NI_N+\beta_SI_S$ is the *force of infection*. Rates and numbers of hosts are nonnegative, but the right-hand side is defined for all real parameters and all states in $\mathbb R^5$, without conditions on their signs.

See [Disease-free equilibrium of the stress-structured SIR model](disease-free-equilibrium-of-the-stress-structured-sir-model.md), [Basic reproduction number of the stress-structured SIR model](basic-reproduction-number-of-the-stress-structured-sir-model.md), [Stability of the disease-free equilibrium of the stress-structured SIR model](stability-of-the-disease-free-equilibrium-of-the-stress-structured-sir-model.md), [Endemic equilibria of the stress-structured SIR model](endemic-equilibria-of-the-stress-structured-sir-model.md), [Forward bifurcation of the stress-structured SIR model](forward-bifurcation-of-the-stress-structured-sir-model.md), [Extinction probabilities of the branching process for the stress-structured SIR model](extinction-probabilities-of-the-stress-structured-sir-branching-process.md) and [Extinction of the branching process for the stress-structured SIR model with several initial hosts](extinction-of-the-stress-structured-sir-branching-process-with-several-hosts.md).

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
