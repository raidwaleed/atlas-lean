# Recombination threshold for the increase of the fittest genotype

Let $A$ be a finite set of alleles and let $w : A^L \to \mathbb{R}_{>0}$ be a fitness landscape on the genotypes with $L$ loci. Let $g_{\max}$ be a genotype with fitness $w_{\max} = w(g_{\max})$, and let $w' > 0$ be a number with $w(g) \le w'$ for every genotype $g \ne g_{\max}$, for instance the largest fitness of these genotypes when there are any. Let the recombination rate $r$ satisfy $0 \le r \le 1$ and

$$r < \frac{w_{\max} - w'}{w_{\max} + w'} .$$

In one generation a population of $N$ individuals, at least one of which has the genotype $g_{\max}$, becomes a population of $M$ individuals in two steps.

1. *Selection.* For some constant $c > 0$, each genotype $g$ is carried after selection by exactly $c\,w(g)$ times as many individuals as before.
2. *Recombination.* For each genotype $g$, exactly the proportion $r$ of the individuals that carry $g$ after selection recombines. The recombining individuals are grouped into pairs, and each member of a pair is replaced by one offspring, which takes its allele at each locus from one of the two members of that pair. The two offspring of a pair need not receive complementary alleles. The other individuals are unchanged.

Then the proportion of $g_{\max}$ after recombination is at least its proportion before selection, and it is strictly larger if some individual of the initial population carries another genotype.

## Remarks

The genotype $g_{\max}$ is the genotype of maximal fitness, since the hypotheses give $w' < w_{\max}$. The statement is about exact counts. These remarks are not part of the formal statement.

The point of the result is peak jumping: on a rugged landscape the global peak may be inaccessible by single mutations from suboptimal peaks, yet obtainable by shuffling alleles of suboptimal peak genotypes. Once recombination has produced $g_{\max}$, a sufficiently low recombination rate prevents recombination from breaking it up faster than selection amplifies it. There is no analogue of this advantage for two-locus systems or smooth landscapes.

The source's claims beyond the statement above. Consider a population with discrete generations and a fixed number of individuals, selection proportional to $w$, and recombination rate $r$, where each individual recombines with probability $r$, whatever its genotype. If $g_{\max}$ is present in the population, its proportion is expected to increase in the next generation provided

$$r < \frac{w_{\max} - w'_{\max}}{w_{\max} + w'_{\max}}$$

(Crona 2018, Theorem 1). Here $w'_{\max}$ is the second-highest fitness. This needs another genotype in the population: if only $g_{\max}$ is present, its proportion stays $1$. This condition is added here, and so is the fixed number of individuals, which need not be the initial number, as the next paragraph says; that the recombination does not depend on the genotype is as in the [recombination-load bound](recombination-load-bound-for-non-optimal-genotypes.md).

For a mixed initial population containing the peak $g_{\max}$, the expected increase also holds, under the same bound on $r$, when the next generation has any prescribed positive size, not necessarily the initial size, with fitness-proportional selection and genotype-independent recombination as above, where the recombining individuals are paired and, if their number is odd, one of them stays unchanged. This is derived here and is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

Write the new proportions as $p_1 = C_1\tilde p_1 / (C_1 \tilde p_1 + C_2 \tilde p_2)$ and $p_2 = C_2 \tilde p_2 / (C_1 \tilde p_1 + C_2 \tilde p_2)$, where $\tilde p_1, \tilde p_2$ are the previous proportions of $g_{\max}$ and of all other genotypes. Non-recombining $g_{\max}$ individuals give $C_1 \ge w_{\max}(1 - r)$, and the [recombination-load bound](recombination-load-bound-for-non-optimal-genotypes.md) gives $C_2 \le w'_{\max}(1 + r)$. Hence, if $\tilde p_2 > 0$, $p_1 > \tilde p_1$ whenever $w_{\max}(1-r) > w'_{\max}(1+r)$, which rearranges to the stated threshold.

## Sources

- K. Crona, *Recombination and peak jumping*, PLoS ONE 13(3) (2018), e0193123, Theorem 1. <https://doi.org/10.1371/journal.pone.0193123> (PMCID: PMC5832230)
