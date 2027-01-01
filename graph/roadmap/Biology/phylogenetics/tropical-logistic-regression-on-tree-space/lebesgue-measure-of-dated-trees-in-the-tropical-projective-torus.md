# Lebesgue measure of dated trees in the tropical projective torus

Let $T$ be a nonempty finite set of taxa and let $(p_1, q_1), \ldots, (p_e, q_e)$ be a list of pairs of taxa. Suppose that there are taxa $a, b, c$ such that the first pair is $(a, b)$ and the pairs $(a, c)$ and $(b, c)$ stand at two different places among the other pairs. Then the set of classes

$$\big[\big(d(p_1, q_1), \ldots, d(p_e, q_e)\big)\big] \in \mathbb{R}^e/\mathbb{R}\mathbf{1},$$

where $d$ runs through the [metrics of dated rooted trees](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-dated-tree-metric.md) on $T$, has Lebesgue measure zero in the tropical projective torus, for Lebesgue measure in the $e-1$ coordinates $v_2-v_1,\ldots,v_e-v_1$.

In particular, since these metrics are symmetric, this holds for $m \ge 3$ taxa and the vector of the distances of all $e = \binom{m}{2}$ unordered pairs of different taxa, listed in any order.

## Proof sketch

Such a metric is an ultrametric, so the largest of the numbers $d(a, b)$, $d(a, c)$, $d(b, c)$ occurs at least twice among them. Hence the coordinates $s = d(a, c) - d(a, b)$ and $t = d(b, c) - d(a, b)$ satisfy $s = 0$, $t = 0$ or $s = t$. The set lies in the union of three hyperplanes of the torus.

The proof uses [Ultrametrics are dated tree metrics](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-ultrametric-iff-is-dated-tree-metric.md).

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
