# Basic reproduction number of the stress-structured SIR model

In the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\mu>0$ and let the parameters $\Lambda,\alpha,\beta_N,\beta_S,\gamma_N,\gamma_S,d_N,d_S$ be nonnegative. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$,

$$S_N^0=\frac{\Lambda}{\alpha+\mu},\qquad S_S^0=\frac{\alpha\Lambda}{\mu(\alpha+\mu)},$$

and

$$F=\begin{pmatrix}\beta_NS_N^0&\beta_SS_N^0\\ \beta_NS_S^0&\beta_SS_S^0\end{pmatrix},\qquad V=\begin{pmatrix}\nu_N&0\\0&\nu_S\end{pmatrix}.$$

1. At every state with $S_N=S_N^0$ and $S_S=S_S^0$, the equations of the infected classes read

    $$\begin{pmatrix}\dot I_N\\ \dot I_S\end{pmatrix}=F\begin{pmatrix}I_N\\ I_S\end{pmatrix}-V\begin{pmatrix}I_N\\ I_S\end{pmatrix}.$$

2. The [basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) $\mathcal R_0=\rho(FV^{-1})$, the spectral radius of the next-generation matrix $FV^{-1}$, is

    $$\mathcal R_0=\mathcal R_{01}+\mathcal R_{02}\quad\text{with}\quad\mathcal R_{01}=\frac{\beta_NS_N^0}{\nu_N},\qquad \mathcal R_{02}=\frac{\beta_SS_S^0}{\nu_S}.$$

See [Disease-free equilibrium of the stress-structured SIR model](disease-free-equilibrium-of-the-stress-structured-sir-model.md) for the state $(S_N^0,S_S^0,0,0,0)$, and [Stability of the disease-free equilibrium of the stress-structured SIR model](stability-of-the-disease-free-equilibrium-of-the-stress-structured-sir-model.md), [Endemic equilibria of the stress-structured SIR model](endemic-equilibria-of-the-stress-structured-sir-model.md) and [Extinction probabilities of the branching process for the stress-structured SIR model](extinction-probabilities-of-the-stress-structured-sir-branching-process.md) for thresholds at $\mathcal R_0=1$ when $\Lambda>0$; the second of these pages also assumes $\beta_N>0$, and the third $\beta_N,\beta_S>0$.

## Proof sketch

The matrix $FV^{-1}$ is the product of the column $(S_N^0,S_S^0)^{\mathsf T}$ and the row $(\beta_N/\nu_N,\beta_S/\nu_S)$. Its eigenvalues are $0$ and the product of the row with the column, which is the nonnegative number $\beta_NS_N^0/\nu_N+\beta_SS_S^0/\nu_S$.

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Eq. for $\mathcal R_0$ (Section 2.2), <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
