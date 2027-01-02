# Smoothing laws of PD hidden Markov models

This page concerns the Poisson-Dirichlet hidden Markov model observed through unlabelled partitions at times $t_0<\dots<t_N$. It asks in what form the law of the latent signal at an observation time can be computed, given all the data, both past and future.

**Setting.** Let $\nabla_\infty=\{x_1\ge x_2\ge\dots\ge0,\ \sum_i x_i\le1\}$ be the ranked infinite simplex and $\mathrm{PD}=\mathrm{PD}(\sigma,\theta)$ the two-parameter Poisson-Dirichlet law on it ($0\le\sigma<1$, $\theta>-\sigma$). This is the law of the decreasing rearrangement of $W_1=V_1$, $W_i=V_i\prod_{j<i}(1-V_j)$, with independent $V_i\sim\mathrm{Beta}(1-\sigma,\theta+i\sigma)$. The latent signal $X=(X(t))_{t\ge0}$ is a two-parameter Poisson-Dirichlet diffusion, a stationary reversible Markov process on $\nabla_\infty$ with invariant law $\mathrm{PD}$. It is the infinite-alleles limit of Wright-Fisher frequency dynamics, and $\sigma=0$ gives the Ethier-Kurtz infinitely-many-neutral-alleles model. At times $t_0<\dots<t_N$ one observes only the unlabelled partition $\Pi^k$ of a sample of size $n_k$ drawn exchangeably from $X(t_k)$ (paintbox sampling), and $\Pi^{0:N}=(\Pi^0,\dots,\Pi^N)$. For a partition $\lambda$, $\mathrm{PD}^\lambda$ denotes the posterior of $\mathrm{PD}$ given a sample with unlabelled partition $\lambda$. The smoothing law of $X(t_k)$ is its conditional law given all the observations $\Pi^{0:N}$. Mixture weights $w_\lambda$ are nonnegative and sum to one.

**Theorem.** Let $\mathcal F$ be the family of finite mixtures $\sum_{\lambda\in\Lambda}w_\lambda\,\mathrm{PD}^\lambda$ over finite sets $\Lambda$ of partitions. Then for every $k<N$ the smoothing law of $X(t_k)$ given $\Pi^{0:N}$ lies in $\mathcal F$ (Theorem 4).

## Proof idea

Smoothing combines the forward pass of the exact filter with a backward cost-to-go recursion of the same form (Proposition 6). The filter and the dual death process are described on the page on exact inference, and the product expansion of paintbox likelihoods has its own page. The details below are our own work, not taken from the source.

Write $P(\lambda\mid x)$ for the probability that a sample drawn from the frequencies $x$ has unlabelled partition $\lambda$, and $h_\lambda(x)$ for the density of $\mathrm{PD}^\lambda$ relative to $\mathrm{PD}$, which is $P(\lambda\mid x)$ divided by its integral against $\mathrm{PD}$. Let $B_k(x)$ be the probability of the later observations $\Pi^{k+1},\dots,\Pi^N$ given $X(t_k)=x$. Then $B_N=1$, and

$$B_{k-1}(x)=\mathbb E\bigl[P(\Pi^k\mid X(t_k))\,B_k(X(t_k))\bigm|X(t_{k-1})=x\bigr].$$

Every $B_k$ is a finite combination of functions $h_\lambda$ with nonnegative coefficients. This holds for $B_N=1=h_{(1)}$, since a single individual always gives the partition $(1)$. If it holds for $B_k$, the product expansion gives $P(\Pi^k\mid x)\,B_k(x)$ the same form. Taking the expectation keeps this form: by duality, the expectation of $h_\mu(X(t_k))$ given $X(t_{k-1})=x$ is the average of $h_{\mu'}(x)$ over the sub-partitions $\mu'$ of $\mu$, weighted by the probability that the dual death process goes from $\mu$ to $\mu'$ in time $t_k-t_{k-1}$, and there are only finitely many of them.

Given $X(t_k)$, the observations up to time $t_k$ are independent of the later ones. So the smoothing law of $X(t_k)$ is, up to normalisation, the filtering law multiplied by $B_k$. The filtering law is a finite mixture of the $\mathrm{PD}^\lambda$, and the product expansion turns each product of two sampling probabilities into a finite combination of single ones. This gives the claimed finite mixture. The observation at time $t_k$ enters only through the filtering law, so it is not counted twice.

## Sources

- M. Dalla Pria, M. Ruggiero and D. Spanò, "Exact inference via quasi-conjugacy in two-parameter Poisson–Dirichlet hidden Markov models", Journal of the American Statistical Association (2026), 1–12, <https://doi.org/10.1080/01621459.2026.2676717>. Numbering as in the preprint arXiv:2512.22098v4, <https://arxiv.org/abs/2512.22098v4>: Theorem 4. Also Theorem 1, part 2, for the same statement, and Proposition 6 for the backward recursion.
