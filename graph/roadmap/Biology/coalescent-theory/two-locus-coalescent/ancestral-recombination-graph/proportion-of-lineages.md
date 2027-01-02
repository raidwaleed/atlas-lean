# Allele frequency from the proportion of ancestral lineages

Consider a biallelic locus in a present-day sample and its dated marginal
coalescent tree. Suppose a single mutation separates the two alleles. The
derived copies form a clade; when the time of the mutation is unknown,
Edge and Coop place it halfway along the branch joining that clade to the
rest of the tree.

At time $t$ before the present, count the $r(t)>0$ distinct lineages
ancestral to the sample. Let $j(t)$ of them carry the focal allele, which
may be either the derived or the ancestral allele. The **proportion-of-lineages
estimator** of the population frequency at that time is

$$
\widehat p(t)=\frac{j(t)}{r(t)}.
$$

Each lineage counts once, regardless of its number of sampled descendants.
For example, at the cut in Fig. 2A of Edge and Coop, two of the five
lineages carry the derived allele, giving an estimate of $2/5$ for that allele.

## Depends on

- [Genome ARGs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [Local trees with node times](../tree-sequence-encoding-represents-local-trees-ex.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), pp. 236–238, Eq. (4), the mutation placement convention following it and Fig. 2A.
