# Expected genetic relatedness from branches

Fix the marginal trees of an ancestral recombination graph (ARG) for $n\ge 1$ diploid
individuals, with the $2n$ tips paired by individual. Take each branch $b$
over the span of its marginal tree, so its descendant set is fixed. Write
$y_{ib}$ for the number of individual $i$'s two tips that descend from $b$.
A mutation on $b$ would give precisely those descendants the new allele. Let
$p_b = \sum_{i=1}^n y_{ib}/(2n)$ be its sample frequency. Use branches
subtending a nonempty proper subset of the tips, so $0<p_b<1$.

The single-site genetic relatedness matrix (GRM) for this mutation has entries

$$
G_b(i,j) = \frac{(y_{ib}-2p_b)(y_{jb}-2p_b)}{2p_b(1-p_b)}.
$$

Under infinite-sites Poisson mutation with common rate $\mu>0$ per unit of
time and sequence length, a branch of duration $t_b$ and genomic span
$\ell_b$ has expected mutation count $w_b=\mu\ell_b t_b$. For positive total
weight, the **expected genetic relatedness matrix** (eGRM) is the branch average

$$
K = \frac{\sum_b w_b G_b}{\sum_b w_b}.
$$

For a single marginal tree the average runs over its own branches.

## Depends on

- [Genome ARGs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Site and branch statistics of a tree sequence](../../site-and-branch-statistics-duality/site-and-branch-statistics.md)
- [Genetic relationship matrix](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/grm.md)

## Sources

- V. Link et al., [*Tree-based QTL mapping with expected local genetic relatedness matrices*](https://edgepopgen.github.io/edgelab/pdf/Link_Schraiber_etal_AJHG_2023.pdf), American Journal of Human Genetics 110 (2023), pp. 2078–2080, Fig. 1B, Eq. (1) with $a=1$, and the local eGRM and diploid simulation methods.
