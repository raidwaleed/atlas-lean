# HAPMIX local-ancestry hidden Markov model

Let $P_1$ and $P_2$ be phased reference haplotype panels of sizes $n_1, n_2 \ge 1$ from two populations, typed at biallelic sites $1, \dots, S$ with $S \ge 1$, and let $r_s \ge 0$ be the genetic distance in Morgans between the sites $s$ and $s + 1$. Haplotype $k$ of panel $j$ carries the allele $t_{jk}(s) \in \{0, 1\}$ at site $s$. The model has nine parameters: $T, \rho_1, \rho_2 \ge 0$ and $\mu_1, p_1, p_2, \theta_1, \theta_2, \theta_3 \in [0, 1]$, with $\mu_2 = 1 - \mu_1$.

The HAPMIX model of an offspring haplotype from a population formed by one admixture event of the two populations is the hidden Markov model with the following states and weights.

- *States.* The hidden state at a site is a triple $(i, j, k)$ of an ancestry $i \in \{1, 2\}$, a panel $j \in \{1, 2\}$ and a haplotype $k$ of panel $j$, which is copied.
- *Initial law.* The state at site $1$ is $(i, j, k)$ with probability $\pi(i, j, k) = \mu_i\, q_i(j) / n_j$, where $q_i(j) = 1 - p_i$ if $j = i$ and $q_i(j) = p_i$ if $j \ne i$.
- *Transitions.* From the state $z$ at site $s < S$, the state at site $s + 1$ is $z'$ with the [HAPMIX transition probability](hapmix-transition-probability.md) $P_{r_s}(z, z')$ over the distance $r_s$.
- *Emissions.* The observation at site $s$ consists of the alleles of all reference haplotypes and the allele of the offspring haplotype at $s$. Given the reference alleles and the state $(i, j, k)$, the offspring carries the allele $t_{jk}(s)$ with probability $1 - \theta$ and the other allele with probability $\theta$, where $\theta = \theta_i$ if $j = i$ and $\theta = \theta_3$ if $j \ne i$.

As a [hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md) with weights that do not depend on time, its states are the pairs $(s, z)$ of a site and a triple: the initial weight of $(s, z)$ is $\pi(z)$ if $s = 1$ and $0$ otherwise, and the transition weight from $(s, z)$ to $(s', z')$ is $P_{r_s}(z, z')$ if $s' = s + 1$ and $0$ otherwise. In particular, all transition weights from the last site are $0$.

See [Diploid HAPMIX hidden Markov model](diploid-hapmix-hidden-markov-model.md) for unphased genotypes, [Detailed balance for the HAPMIX transitions](detailed-balance-for-hapmix-transitions.md) for detailed balance over each distance, [HAPMIX transitions within one population](hapmix-transitions-within-one-population.md) for the relation to the Li–Stephens model, and [HAPMIX transition probabilities from Poisson switch points](hapmix-transitions-from-poisson-switch-points.md) for the generative description of the transitions.

## Remarks

There are $2(n_1+n_2)$ triples $(i, j, k)$. The parameter $T$ is the number of generations since the admixture, which need not be an integer here, $\mu_i$ is the proportion of ancestry $i$, $p_i$ is the miscopying probability, that is, the probability that a draw of the copied haplotype in ancestry $i$ takes the panel of the other population, and $\rho_i$ is the rate per Morgan of the points within a segment of ancestry $i$ at which the copied haplotype is drawn anew.

These remarks are not part of the definition. When the observations have positive likelihood, posterior ancestry probabilities at each site follow from the forward–backward algorithm, as sums of [smoothed state weights](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/smoothed.md), and posterior state paths can be sampled jointly; the condition on the likelihood is added here. Nonzero miscopying can absorb incomplete lineage sorting and reference-panel mismatch; without it spurious ancestry breaks can appear. Comparing likelihoods across $T$ can be used to estimate the time since admixture.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3) and "Diploid genotype data from the admixed population"), <https://doi.org/10.1371/journal.pgen.1000519>.
