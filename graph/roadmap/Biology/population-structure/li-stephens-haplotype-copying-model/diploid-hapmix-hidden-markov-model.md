# Diploid HAPMIX hidden Markov model

Take the panels, the sites $1, \dots, S$, the distances $r_s$ and the nine parameters of the [haploid HAPMIX model](hapmix-local-ancestry-hidden-markov-model.md), with its states $z = (i, j, k)$, its initial law $\pi$, and its [transition probabilities](hapmix-transition-probability.md) $P_r$. The diploid HAPMIX model of the unphased genotypes of an individual, $g \in \{0, 1, 2\}$ at each site, is the hidden Markov model with the following states and weights.

- *States.* The hidden state at a site is an ordered pair $(z_1, z_2) = (i_1, j_1, k_1, i_2, j_2, k_2)$ of haploid states.
- *Initial law and transitions.* The two haploid states evolve independently: the pair at site $1$ is $(z_1, z_2)$ with probability $\pi(z_1)\,\pi(z_2)$, and from $(z_1, z_2)$ at site $s < S$ the pair at site $s + 1$ is $(z_1', z_2')$ with probability $P_{r_s}(z_1, z_1')\,P_{r_s}(z_2, z_2')$.
- *Emissions.* The observation at a site consists of the alleles of all reference haplotypes and the genotype $g$. Given the reference alleles and the pair $(z_1, z_2)$, the genotype is the sum of two independent alleles, each emitted from its haploid state as in the haploid model. If $e(z, a)$ is the haploid probability of the allele $a \in \{0, 1\}$ from the state $z$, then

    $$P(g \mid z_1, z_2) = \sum_{\substack{a_1, a_2 \in \{0, 1\}\\ a_1 + a_2 = g}} e(z_1, a_1)\, e(z_2, a_2).$$

As in the haploid model, the states of the hidden Markov model with weights that do not depend on time are the pairs of a site and a pair of haploid states; it starts at site $1$, it moves from each site $s < S$ to the site $s + 1$, and all transition weights from the last site are $0$.

## Remarks

These remarks are not part of the definition. When the observations have positive likelihood, the model yields posterior probabilities of carrying $0$, $1$ or $2$ alleles of each ancestry and phases the data with respect to ancestry; the condition on the likelihood is added here.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods ("Diploid genotype data from the admixed population"), <https://doi.org/10.1371/journal.pgen.1000519>.
