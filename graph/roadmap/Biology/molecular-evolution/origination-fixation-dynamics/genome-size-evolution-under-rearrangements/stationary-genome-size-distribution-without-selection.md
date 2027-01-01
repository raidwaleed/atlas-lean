# Stationary genome size distribution without selection

**Generational chain.** In each generation a genome of size $s$ undergoes a Poisson$(\mu s)$ number of mutations, $\mu = \mu_{\mathrm{ins}} + \mu_{\mathrm{sdel}} + \mu_{\mathrm{dup}} + \mu_{\mathrm{ldel}}$, each of type chosen in proportion to its rate and acting as in the single-mutation chain (small indels of bounded length, duplications and large deletions of size uniform between $1$ and the current size). Sizes ending at $0$ are reassigned to $1$, giving a transition matrix $M_G$ on $\mathbb N^\ast = \{1, 2, \dots\}$. Without selection the population size distribution evolves as $\nu_{t+1} = \nu_t M_G$.

**Theorem 1 (Doeblin's condition in $g$ steps).** If a stochastic matrix $M$ on a countable space $S$ satisfies $(M^g)_{i\, i_f} \ge \varepsilon$ for all $i \in S$, for some $g \ge 1$, state $i_f$ and $\varepsilon > 0$, then $M$ has a unique stationary distribution $\pi$, and for every initial distribution $\mu$

$$\|\mu M^t - \pi\|_1 \le 2(1 - \varepsilon)^{\lfloor t/g \rfloor}, \qquad t \ge 0 .$$

**Theorem 2.** If $(2\log 2 - 1)\,\mu_{\mathrm{dup}} < \mu_{\mathrm{ldel}}$, then $M_G$ has a unique stationary distribution $\nu_\infty$ and $\lim_{t \to \infty} \|\nu_0 M_G^t - \nu_\infty\|_1 = 0$ for every initial distribution $\nu_0$. Genome size therefore stays bounded in distribution, whatever the rates of small insertions such as transposable element activity.

## Depends on

- [The single-mutation kernel](../one-mutation-kernel.md) — the size transition for each mutation in a generation.
- [Logarithmic drift of genome size after a large deletion](logarithmic-drift-after-a-large-deletion.md) — the mean change of $\log$ size after a large deletion tends to $-1$.
- [Logarithmic drift of genome size after a duplication](logarithmic-drift-after-a-duplication.md) — the mean change of $\log$ size after a duplication tends to $2\log 2-1$.
- [Logarithmic drift of genome size after a small insertion](logarithmic-drift-after-a-small-insertion.md) — the mean change of $\log$ size after a small insertion tends to $0$.
- [Logarithmic drift of genome size after a small deletion](logarithmic-drift-after-a-small-deletion.md) — the mean change of $\log$ size after a small deletion tends to $0$.

## Proof depends on

- [Shrinking of large genomes](shrinking-of-large-genomes.md) — the drift threshold and bounds on the probability of being at or below it after $n$ mutations.

## Expansion

Take the state $1$ as the target; full communication of the states of $M_G$ is unnecessary. Since $\mathbb N^\ast$ is infinite, transition probabilities into a fixed state are not automatically bounded below. Split the space at the threshold $\tilde s$ of the drift lemma. Each small size can reach the target $1$ in one generation with positive probability, so from the finite set of small sizes it is reached with probability at least the minimum $\varepsilon_1 > 0$ (Lemma 1). From a large size, the number of mutations in one generation is of order $\mu s$, enough (by Chebyshev's inequality) for the negative logarithmic drift to bring the genome below $\tilde s$ with probability bounded away from $0$. Combining both steps verifies Doeblin's condition with $g = 2$, and Theorem 1 gives existence, uniqueness and geometric convergence. Bounds on the quantiles of $\nu_\infty$ follow from Cantelli's inequality (Lemma 3, Proposition 1).

## Related topics

- [Stationary genome size distribution for general rearrangement laws](stationary-genome-size-distribution-for-general-rearrangement-laws.md) extends Theorem 2 to other size laws of the four mutation types, under an irreducibility hypothesis.

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, Theorems 1-2, Lemmas 1-3 and Proposition 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982.
