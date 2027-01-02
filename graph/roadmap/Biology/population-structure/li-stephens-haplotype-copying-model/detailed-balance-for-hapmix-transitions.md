# Detailed balance for the HAPMIX transitions

Let $\pi$ and $P_r$ be the law on the states and the [HAPMIX transition probability](hapmix-transition-probability.md) over the genetic distance $r \ge 0$, for panels of sizes $n_1, n_2 \ge 1$ and parameters $T, \rho_1, \rho_2 \ge 0$ and $\mu_1, p_1, p_2 \in [0, 1]$. Then, for all states $z$ and $z'$,

$$\pi(z)\,P_r(z, z') = \pi(z')\,P_r(z', z).$$

## Remarks

These remarks are not part of the formal statement. For any distances between neighbouring sites, the hidden triples along the genome in the [HAPMIX model](hapmix-local-ancestry-hidden-markov-model.md), read from the last site to the first, form the Markov chain with the initial law $\pi$ and the same transition probabilities over the same distances, by detailed balance over each distance; in this sense the process along the genome is reversible. If all distances between neighbouring sites are equal, these triples form a reversible Markov chain in the usual sense, since its initial law is $\pi$: read in the two directions they have the same law. The reading of the word reversible for unequal distances is added here.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3)), <https://doi.org/10.1371/journal.pgen.1000519>.
