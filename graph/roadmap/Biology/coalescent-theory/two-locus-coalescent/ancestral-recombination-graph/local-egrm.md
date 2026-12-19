# Local eGRM for a genomic window

Fix a genomic window $W$ of positive length within a tree sequence on a
sample of diploid individuals. Let $I_k$ be the intervals of the marginal
trees that overlap $W$ in positive length. For each such tree, compute its
own [expected genetic relatedness matrix](branch-egrm.md) $K_k$ by averaging
the single-site matrices of its branches with weights proportional to their
expected mutation counts. Each tree must have positive total branch weight.

The **local eGRM** used by Link et al. for the window is

$$
A_W = \sum_k \frac{|I_k\cap W|}{|W|}\, K_k,
$$

where $|\cdot|$ denotes genomic length. Thus the branch weights are normalized
within a tree; the weight of that tree in the second average is the fraction
of the window it covers.

## Depends on

- [Expected genetic relatedness from branches](branch-egrm.md)
- [Tree-sequence windows and branch statistics](../../site-and-branch-statistics-duality/site-and-branch-statistics.md)

## Sources

- V. Link et al., [*Tree-based QTL mapping with expected local genetic relatedness matrices*](https://edgepopgen.github.io/edgelab/pdf/Link_Schraiber_etal_AJHG_2023.pdf), American Journal of Human Genetics 110 (2023), p. 2079, local eGRM methods, paragraph on combining trees in a window.
