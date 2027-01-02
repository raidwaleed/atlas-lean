# Extinction probabilities of the branching process for the stress-structured SIR model

With the parameters of the [stress-structured SIR model](stress-structured-sir-model-and-outbreak-probability.md), let $\Lambda,\mu,\beta_N,\beta_S>0$ and $\alpha,\gamma_N,\gamma_S,d_N,d_S\ge 0$. Put $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$,

$$S_N^0=\frac{\Lambda}{\alpha+\mu},\qquad S_S^0=\frac{\alpha\Lambda}{\mu(\alpha+\mu)},\qquad \mathcal R_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S},$$

and $D_j=\nu_j+\beta_j(S_N^0+S_S^0)$. Consider the Galton–Watson process with two types of infected hosts, $N$ (normal) and $S$ (stressed), in which each host is replaced in the next generation, independently of the others, as follows.

- A host of type $N$ is replaced by two hosts of type $N$ with probability $\beta_NS_N^0/D_N$, by one host of each type with probability $\beta_NS_S^0/D_N$, and by no host with probability $\nu_N/D_N$.
- A host of type $S$ is replaced by two hosts of type $S$ with probability $\beta_SS_S^0/D_S$, by one host of each type with probability $\beta_SS_N^0/D_S$, and by no host with probability $\nu_S/D_S$.

Let $q_j$ be the extinction probability of the process started from one host of type $j$, that is, the supremum over $k$ of the probability that there is no host in generation $k$. Then:

1. The three probabilities of each type add up to $1$, and the offspring generating functions are, for all real $u_N,u_S$,

    $$f_N(u_N,u_S)=\frac{\beta_NS_N^0u_N^2+\beta_NS_S^0u_Nu_S+\nu_N}{D_N},\qquad f_S(u_N,u_S)=\frac{\beta_SS_S^0u_S^2+\beta_SS_N^0u_Nu_S+\nu_S}{D_S}.$$

2. The pair $(q_N,q_S)$ is the least fixed point of $\mathbf f=(f_N,f_S)$ in $[0,1]^2$ for the componentwise order.
3. If $\mathcal R_0\le 1$, then $q_N=q_S=1$.
4. If $\mathcal R_0>1$, then $0<q_N<1$ and $0<q_S<1$, and $(q_N,q_S)$ is the only fixed point of $\mathbf f$ in $(0,1)^2$.

See [Basic reproduction number of the stress-structured SIR model](basic-reproduction-number-of-the-stress-structured-sir-model.md) for $\mathcal R_0$, and [Extinction probabilities of a multitype Galton–Watson process](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-2.md) for the general definition. See [Extinction of the branching process for the stress-structured SIR model with several initial hosts](extinction-of-the-stress-structured-sir-branching-process-with-several-hosts.md) for the relation to the continuous-time Markov chain version of the model and for several initial hosts.

## Remarks

The source's claims beyond the statement above. If $\mathcal R_0>1$, $\beta_S>\beta_N$ and $\nu_S<\nu_N$, then $q_S<q_N$: an outbreak is more probable after the introduction of one stressed infected host than after that of one normal infected host. The number $\mathcal R_0$ does not depend on the first infected host, so it does not show this difference.

Items 1 to 3 also hold if $\Lambda$, $\beta_N$ or $\beta_S$ is $0$.

## Proof sketch

By [Multitype extinction probabilities are the least fixed point](../../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob-2.md), $(q_N,q_S)$ is the least fixed point of $\mathbf f$ in $[0,1]^2$. For $\mathbf u\in[0,1]^2$ put $w=S_N^0(1-u_N)+S_S^0(1-u_S)\ge 0$. Then $\mathbf u$ is a fixed point of $\mathbf f$ if and only if

$$1-u_N=\frac{\beta_Nw}{\nu_N+\beta_Nw},\qquad 1-u_S=\frac{\beta_Sw}{\nu_S+\beta_Sw}.$$

If $w=0$, this gives $\mathbf u=(1,1)$. If $w>0$, inserting these values into the definition of $w$ gives $h(w)=1$ with

$$h(w)=\frac{\beta_NS_N^0}{\nu_N+\beta_Nw}+\frac{\beta_SS_S^0}{\nu_S+\beta_Sw}.$$

The function $h$ is continuous and nonincreasing on $[0,\infty)$, and strictly decreasing if $\mathcal R_0>0$. It tends to $0$ at infinity, and $h(0)=\mathcal R_0$. So $(1,1)$ is the only fixed point in $[0,1]^2$ if $\mathcal R_0\le 1$, and there is exactly one other if $\mathcal R_0>1$. Both of its coordinates lie in $(0,1)$, since $\beta_N,\beta_S>0$.

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Theorem 7, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
