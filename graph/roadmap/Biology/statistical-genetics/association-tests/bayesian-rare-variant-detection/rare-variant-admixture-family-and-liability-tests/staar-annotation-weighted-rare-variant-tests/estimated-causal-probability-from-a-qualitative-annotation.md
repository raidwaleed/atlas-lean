# Estimated causal probability of a variant from a qualitative annotation

Let a qualitative annotation mark a functional group $F$ in a set of variants: it has the value
$A_x = 1$ for the variants $x$ in $F$ and $A_x = 0$ for the other variants. The estimated probability
that a variant $x$ is causal is

$$\hat\pi_x = A_x = \begin{cases} 1 & \text{if } x \in F, \\ 0 & \text{if } x \notin F. \end{cases}$$

See
[Estimated causal probability of a variant from a quantitative annotation](estimated-causal-probability-from-a-quantitative-annotation.md)
for an annotation with real values. See
[Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md),
[Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md) and
[Annotation-weighted ACAT-V statistic](annotation-weighted-acat-v-statistic.md) for the statistics in which
the estimates are weights.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
