# Stationary genome size distribution for general rearrangement laws

**Generational chain.** Keep the generational chain of the [stationary genome size distribution without selection](stationary-genome-size-distribution-without-selection.md): in each generation a genome of size $s$ undergoes a Poisson$(\mu s)$ number of mutations, $\mu = \mu_{\mathrm{ins}} + \mu_{\mathrm{sdel}} + \mu_{\mathrm{dup}} + \mu_{\mathrm{ldel}}$, each of type chosen in proportion to its rate, and sizes ending at $0$ are reassigned to $1$. Now each mutation type changes the size according to its own law, which may depend on the current size, in place of the uniform laws of the [single-mutation kernel](../one-mutation-kernel.md). Write $S_n$ for the size after $n$ mutations and $M_G$ for the resulting transition matrix on $\mathbb N^\ast = \{1, 2, \dots\}$.

**Corollary (general rearrangement laws).** Suppose that $M_G$ is irreducible on $\mathbb N^\ast$: for all sizes $s, s' \ge 1$ some power $M_G^n$ has a positive $(s, s')$ entry. Suppose also that for some positive increasing scaling $f$ of genome size the asymptotic mean jumps $\delta_{\mathrm{type}} = \lim_{s\to\infty}\mathbb E[f(S_{n+1}) - f(s) \mid S_n = s,\ \text{type}]$ exist, with $\delta_{\mathrm{ldel}} \le 0$, $\delta_{\mathrm{dup}} \ge 0$, $\delta_{\mathrm{ins}} \ge 0$, $\delta_{\mathrm{sdel}} \le 0$ and at least one of them nonzero, and satisfy

$$\mu_{\mathrm{ldel}}\,\delta_{\mathrm{ldel}} + \mu_{\mathrm{dup}}\,\delta_{\mathrm{dup}} + \mu_{\mathrm{ins}}\,\delta_{\mathrm{ins}} + \mu_{\mathrm{sdel}}\,\delta_{\mathrm{sdel}} < 0 .$$

If moreover the mean return time of $M_G$ to some size is finite, then $M_G$ has a unique stationary distribution $\nu_\infty$ and $\lim_{t \to \infty} \|\nu_0 M_G^t - \nu_\infty\|_1 = 0$ for every initial distribution $\nu_0$ on $\mathbb N^\ast$.

For uniform rearrangement laws and $f = \log$, the indel terms vanish and this is the condition of Theorem 2 of the page on the stationary distribution without selection; for other scalings, such as $f = \mathrm{id}$, the indel terms remain in the condition.

The irreducibility hypothesis cannot be dropped. If every mutation changes the size by an even number of bases and never empties the genome, then $M_G$ keeps the parity of the size. The laws started at sizes $1$ and $2$ then stay at $\ell^1$ distance $2$, so they cannot both converge to one $\nu_\infty$, although such laws can have the asymptotic mean jumps of the uniform laws.

## Depends on

- [Stationary genome size distribution without selection](stationary-genome-size-distribution-without-selection.md) — the generational chain and the uniform case.
- [The single-mutation kernel](../one-mutation-kernel.md) — the uniform laws that the general laws replace.

## Expansion

The route of Theorem 2 should carry over. Split the space at a threshold $\tilde s$ above which the mean jump of $f$ per generation is negative. Irreducibility gives a fixed target size $s_f \le \tilde s$ reached from the finitely many small sizes within a bounded number of generations with probability bounded below. From a large size, the negative drift of $f$ brings the genome below $\tilde s$ with probability bounded away from $0$. Doeblin's condition for some power of $M_G$, and with it Theorem 1 of the page on the stationary distribution without selection, would follow if that probability were bounded below uniformly within a fixed number of generations, which the drift alone does not give; the finite mean return time gives existence, uniqueness and convergence in any case, since $M_G$ is irreducible and aperiodic (a generation has no mutation with probability $e^{-\mu s} > 0$). A good expansion checks which control of the spread of the jumps $f(S_{n+1}) - f(s)$ the second step needs (the uniform case uses Chebyshev's inequality), and whether the asymptotic mean jumps alone provide it.

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, Corollary 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982 (not read; unverified).
