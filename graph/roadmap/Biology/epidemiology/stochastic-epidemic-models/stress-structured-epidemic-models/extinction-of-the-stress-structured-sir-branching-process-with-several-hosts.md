# Extinction of the branching process for the stress-structured SIR model with several initial hosts

With the parameters of the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\Lambda,\mu,\beta_N,\beta_S>0$ and $\alpha,\gamma_N,\gamma_S,d_N,d_S\ge 0$. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$ and

$$S_N^0=\frac{\Lambda}{\alpha+\mu},\qquad S_S^0=\frac{\alpha\Lambda}{\mu(\alpha+\mu)},\qquad \mathcal R_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S}.$$

In the continuous-time Markov chain version of the model, an infected host of type $j\in\{N,S\}$ leaves the infected class at rate $\nu_j$, and it infects susceptible hosts of type $k\in\{N,S\}$, which become infected hosts of type $k$, at rate $\beta_jS_k$ while it stays infected itself. The *associated branching process* near the disease-free state has the constants $S_k^0$ in place of the numbers $S_k$: independently of the others, a host of type $j$ disappears at rate $\nu_j$ and produces a new host of type $k$ at rate $\beta_jS_k^0$. Replacing each host at the first of these events by the hosts that are present after it gives the two-type Galton–Watson process of [Extinction probabilities of the branching process for the stress-structured SIR model](extinction-probabilities-of-the-stress-structured-sir-branching-process.md). Let $q_N,q_S$ be its extinction probabilities and $\mathbf f=(f_N,f_S)$ its offspring generating functions.

1. If $\alpha>0$, the Galton–Watson process is positively regular: all entries of its mean matrix are positive. For every $\alpha\ge 0$ it is nonsingular: it is not the case that each host is replaced by exactly one host with probability $1$.
2. The associated branching process, started from $i_{N0}$ hosts of type $N$ and $i_{S0}$ hosts of type $S$, dies out with probability

    $$\mathbb P_{\mathrm{ext}}=q_N^{\,i_{N0}}\,q_S^{\,i_{S0}},$$

    where $(q_N,q_S)$ is the least fixed point of $\mathbf f$ in $[0,1]^2$.
3. If $\mathcal R_0\le 1$, then $\mathbb P_{\mathrm{ext}}=1$. If $\mathcal R_0>1$ and $i_{N0}+i_{S0}\ge 1$, then $\mathbb P_{\mathrm{ext}}<1$.

## Remarks

The source's claims beyond the statement above. The second sentence of item 1, item 2 and the first sentence of item 3 also hold if $\Lambda$, $\beta_N$ or $\beta_S$ is $0$, with the same definitions. If $\mathcal R_0>1$ and one of $\beta_N,\beta_S$ is $0$, then $\mathbb P_{\mathrm{ext}}<1$ if and only if there is an initial host of the type with the positive transmission rate.

## Proof sketch

Put $D_j=\nu_j+\beta_j(S_N^0+S_S^0)$. The mean matrix has the entries $\beta_N(2S_N^0+S_S^0)/D_N$ and $\beta_NS_S^0/D_N$ in the row of type $N$, and $\beta_SS_N^0/D_S$ and $\beta_S(S_N^0+2S_S^0)/D_S$ in the row of type $S$. They are positive for $\alpha>0$, since then $S_N^0,S_S^0>0$. A host is never replaced by exactly one host, so the process is nonsingular.

The total rate of the events of one host is bounded, so the associated process has only finitely many events in a finite time. Almost surely, it dies out if and only if its total number of events is finite, which holds if and only if the embedded Galton–Watson process dies out. The families of the initial hosts are independent, which gives the product. Item 3 follows from the values of $q_N$ and $q_S$ on the page on the extinction probabilities: both are $1$ if $\mathcal R_0\le 1$, and both are less than $1$ if $\mathcal R_0>1$.

## Expansion

Check with the source how its Theorem 7 describes the associated branching process and under which conditions on the parameters it calls this process positive, regular and nonsingular. Then write out the proof of the relation between the process in continuous time and the Galton–Watson process.

## Depends on

- [Extinction probabilities of the branching process for the stress-structured SIR model](extinction-probabilities-of-the-stress-structured-sir-branching-process.md) for the Galton–Watson process and for $q_N$, $q_S$ and $\mathbf f$
- [Stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md) for the parameters

## Proof depends on

- [Extinction probabilities of the branching process for the stress-structured SIR model](extinction-probabilities-of-the-stress-structured-sir-branching-process.md) for the values of $q_N$ and $q_S$ in item 3

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Theorem 7, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).

The conditions $\alpha>0$ in item 1 and $i_{N0}+i_{S0}\ge 1$ in item 3 are added here: for $\alpha=0$ a host of type $N$ produces no host of type $S$, and without initial hosts $\mathbb P_{\mathrm{ext}}=1$. The proof sketch is derived here.
