# Epsilon-complementary slackness implies near-optimality

Let $c(i,j)$ be integer costs
and $p(j)$ integer object prices, for persons $i$ and objects $j$ in $\{0,\dots,n-1\}$, and let
a permutation $\sigma$ of $\{0,\dots,n-1\}$ and the prices $p$ satisfy epsilon-complementary
slackness with a real tolerance $\varepsilon$ (which includes $\varepsilon \ge 0$). Then for
every permutation $\tau$ of $\{0,\dots,n-1\}$,

$$
\sum_i c(i,\sigma(i)) \le \sum_i c(i,\tau(i)) + n\varepsilon .
$$

In particular, if every cost $c(i,j)$ is a multiple of $n+1$ and $\varepsilon = 1$, then
$\sum_i c(i,\sigma(i)) \le \sum_i c(i,\tau(i))$ for every permutation $\tau$, so $\sigma$ is
optimal. For $n = 0$ both sums are empty.

## Proof sketch

Argument given here; not taken from the source. Summing $c(i,\sigma(i))+p(\sigma(i))\le c(i,\tau(i))+p(\tau(i))+\varepsilon$ over $i$ and using that both $\sigma$ and $\tau$ are bijections, the prices cancel: $\sum_i c(i, \sigma(i)) - n\varepsilon \le \sum_i c(i, \tau(i))$. With scaled costs and $\varepsilon=1$, any positive cost difference would be at least $n+1>n$.

## Sources

- D. P. Bertsekas, *Network Optimization: Continuous and Discrete Models*, Athena Scientific (1998) (not read; unverified). The proof is derived here.
