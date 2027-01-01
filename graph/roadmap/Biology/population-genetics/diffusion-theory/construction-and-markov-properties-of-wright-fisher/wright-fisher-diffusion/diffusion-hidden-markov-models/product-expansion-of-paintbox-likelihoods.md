# Product expansion of paintbox likelihoods

This page concerns unlabelled partitions obtained by paintbox sampling from fixed frequencies in the ranked infinite simplex. It asks how the product of the probabilities of two such partitions, sampled from the same frequencies, can be rewritten as a combination of single sampling probabilities.

**Setting.** Let $\nabla_\infty=\{x_1\ge x_2\ge\dots\ge0,\ \sum_i x_i\le1\}$ be the ranked infinite simplex. Given frequencies $x\in\nabla_\infty$, a sample of size $n$ is drawn exchangeably from $x$ (paintbox sampling). Each individual independently receives index $i\ge1$ with probability $x_i$, or falls into the dust with the remaining probability $x_0=1-\sum_{i\ge1}x_i$. Individuals with a common index are grouped, each individual in the dust forms a block of its own, and only the unlabelled partition, that is the block-size pattern, is recorded. Write $\mathcal P_n$ for the set of unlabelled partitions of $n$. A partition $\omega=(\omega_1,\dots,\omega_\ell)\in\mathcal P_n$ has $\ell$ blocks and $|\omega|=\sum_i\omega_i=n$. $P(\omega\mid x)$ is the probability of block-size pattern $\omega$ given frequencies $x$; explicitly

$$P(\omega\mid x)=C(\omega)\sum_{(i_1,\dots,i_\ell)\in I(\omega)}x_{i_1}^{\omega_1}\cdots x_{i_\ell}^{\omega_\ell},$$

where $C(\omega)$ is the number of set partitions of $\{1,\dots,n\}$ with block-size sequence $\omega$, and $I(\omega)$ is the set of all $(i_1,\dots,i_\ell)$ with entries $i_j\ge0$ whose positive entries are distinct and in which $i_j=0$ only if $\omega_j=1$. Without dust, only distinct positive indices contribute. The dust terms are our own work, not taken from the source. For partitions $\omega\in\mathcal P_n$, $\gamma\in\mathcal P_m$, $\mathrm{coag}(\omega,\gamma)$ is the set of partitions of $n+m$ obtained by merging blocks of $\omega$ with blocks of $\gamma$. For $\mu\in\mathcal P_{n+m}$, $H(\omega,\gamma\mid\mu)$ is the conditional probability, given that the paintbox partition of all $n+m$ samples is $\mu$, that the first $n$ samples form $\omega$ and the last $m$ samples form $\gamma$. This probability is a sum of joint hypergeometric probabilities, does not depend on $x$, and vanishes unless $\mu\in\mathrm{coag}(\omega,\gamma)$.

**Proposition.** (Proposition 2, product expansion.) For all $x\in\nabla_\infty$,

$$P(\omega\mid x)\,P(\gamma\mid x)=\sum_{\mu\in\mathrm{coag}(\omega,\gamma)}H(\omega,\gamma\mid\mu)\,P(\mu\mid x),$$

with explicit combinatorial coefficients $H\ge0$ (Proposition 4).

## Sources

- M. Dalla Pria, M. Ruggiero and D. Spanò, "Exact inference via quasi-conjugacy in two-parameter Poisson–Dirichlet hidden Markov models", Journal of the American Statistical Association (2026), 1–12, <https://doi.org/10.1080/01621459.2026.2676717>. Numbering as in the preprint arXiv:2512.22098v4, <https://arxiv.org/abs/2512.22098v4>: Proposition 2, with the coefficients $H$ made explicit in Proposition 4.
