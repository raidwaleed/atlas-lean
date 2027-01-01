# Sequential composition of couplings and contraction of a common kernel

Let $\mu, \nu$ be discrete probability distributions on a set $\alpha$ and let $\varepsilon,\eta\in[0,\infty]$. [Coupled within](approximate-coupling.md) $\varepsilon$ means that some coupling of the two distributions has disagreement probability at most $\varepsilon$. A kernel $f$ from $\alpha$ to a set $\beta$ gives a discrete probability distribution $f(a)$ on $\beta$ for each $a\in\alpha$, and $\mu f=\sum_a\mu(a)f(a)$ is the mixture.

1. Let $f,g$ be kernels from $\alpha$ to $\beta$. If $\mu, \nu$ are coupled within $\varepsilon$ and $f(a), g(a)$ are coupled within $\eta$ for every $a$ in the support of $\nu$, then the mixtures $\mu f$ and $\nu g$ are coupled within $\varepsilon + \eta$.
2. Let $\rho,\sigma$ be discrete probability distributions on $\beta$ and let $h:\alpha\times\beta\to\gamma$ be a map to a set $\gamma$. If $\mu,\nu$ are coupled within $\varepsilon$ and $\rho,\sigma$ are coupled within $\eta$, then the law of $h(a,b)$ for independent $a\sim\mu$, $b\sim\rho$ and its law for independent $a\sim\nu$, $b\sim\sigma$ are coupled within $\varepsilon+\eta$.
3. Let $\alpha,\beta$ be finite and let $K$ be a kernel from $\alpha$ to $\beta$. Write $\delta(p,q)=\max_S|p(S)-q(S)|$, the maximum over all subsets $S$, for the statistical distance, and let $D = \max_{a, a'}\delta(K(a), K(a'))$ be the largest distance between two rows of $K$. Then $\delta(\mu K, \nu K) \le D\, \delta(\mu, \nu)$.

## Proof sketch

Item 1 follows from the [event characterization of approximate couplings](maximal-coupling-theorem.md): for every event $S$, $\mu f(S) \le \nu f(S) + \varepsilon$ and $\nu f(S) \le \nu g(S) + \eta$. Item 2 is item 1 for the kernels that send $a$ to the law of $h(a,b)$ with $b\sim\rho$ and with $b\sim\sigma$; for each $a$ these two laws are coupled within $\eta$, because [a common map preserves approximate couplings](map.md). For item 3, take an optimal coupling $\omega$ of $\mu, \nu$ and write $\mu K - \nu K = \sum_{a \ne a'} \omega(a,a')(K(a) - K(a'))$; each row difference has half-$\ell_1$ norm at most $D$ and the total off-diagonal mass is $\delta(\mu,\nu)$.

## Sources

- D. A. Levin and Y. Peres, "Markov Chains and Mixing Times", American Mathematical Society, 2nd ed., 2017.
