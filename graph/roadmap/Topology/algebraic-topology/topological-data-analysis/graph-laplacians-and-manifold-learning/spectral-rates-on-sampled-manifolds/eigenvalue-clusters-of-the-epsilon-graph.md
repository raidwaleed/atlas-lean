# Eigenvalue clusters of the epsilon graph

Use the [epsilon graph comparison parameters](epsilon-graph-comparison-parameters.md) and put $\tau=\varepsilon+s/\varepsilon+\theta$. Fix $\ell$ with $\nu_\ell>0$. Let $0=\lambda_1<\lambda_2<\dots<\lambda_r=\nu_\ell<\lambda_{r+1}$ be the first $r+1$ distinct eigenvalues of $\Delta_p$, let $k_1,\dots,k_r$ be the multiplicities of the first $r$ of them, $N_a=k_1+\dots+k_a$, $N_0=0$ and $g=\min_{1\le a\le r}(\lambda_{a+1}-\lambda_a)$.

There are positive constants $c,c_\ell,C_\ell$ that are independent of $n,\varepsilon,s,\theta$ such that the following holds if $E_\ell\nu_\ell\le c_\ell$. We have $C_\ell\tau\le\sigma g/4$ and $n>N_r$, and with probability at least $1-C_\ell n\exp(-cn\theta^2s^m)$

$$
|\nu_j^\varepsilon-\sigma\lambda_a|\le C_\ell\tau\quad(1\le a\le r,\ N_{a-1}<j\le N_a),\qquad \nu_j^\varepsilon\ge\sigma\lambda_{r+1}-C_\ell\tau\quad(N_r<j\le n).
$$

On this event, for $1\le a\le r$, the span $F_a$ of the eigenspaces of $L_\varepsilon$ for the eigenvalues in $[\sigma\lambda_a-\sigma g/4,\sigma\lambda_a+\sigma g/4]$ has dimension $k_a$. All other eigenvalues of $L_\varepsilon$ have a distance of at least $3\sigma g_a/4$ from $\sigma\lambda_a$, where $g_a$ is the distance of $\lambda_a$ from the other eigenvalues of $\Delta_p$. The eigenvectors for the eigenvalue $\nu_\ell^\varepsilon$ lie in $F_r$.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

- [Variational eigenvalue bound with an auxiliary density](variational-eigenvalue-bound-with-an-auxiliary-density.md), for the indices up to $N_r+1$

## Expansion

Compare the use of the gaps with the projection argument in the cited article.

## Sources

- J. Calder and N. García Trillos, *Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*, Appl. Comput. Harmon. Anal. 60 (2022), 123–175, <https://doi.org/10.1016/j.acha.2022.02.004>; in arXiv:1910.13476v2, §4.1, pp. 27–29 (not read; unverified): background, for the separation of the eigenvalues.
- The statement in this form and its proof are derived here.
