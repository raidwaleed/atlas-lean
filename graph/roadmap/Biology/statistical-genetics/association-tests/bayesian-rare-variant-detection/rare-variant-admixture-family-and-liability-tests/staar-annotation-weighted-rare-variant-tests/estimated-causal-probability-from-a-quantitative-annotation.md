# Estimated causal probability of a variant from a quantitative annotation

Let a quantitative annotation give each variant $x$ of a finite set of $M \ge 1$ sequenced variants a
real value $A_x$. The estimated probability that a variant $x$ of this set is causal is

$$\hat\pi_x = \frac{\operatorname{rank}(A_x)}{M},$$

where $\operatorname{rank}(A_x)$ is the number of variants $y$ of the set, $x$ included, with
$A_y \le A_x$. Tied values share the largest of their ranks.

See
[Estimated causal probability of a variant from a qualitative annotation](estimated-causal-probability-from-a-qualitative-annotation.md)
for an annotation that marks a functional group. See
[Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md),
[Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md) and
[Annotation-weighted ACAT-V statistic](annotation-weighted-acat-v-statistic.md) for the statistics in which
the estimates are weights.

## Remarks

The source's claims beyond the statement above.

The $M$ variants are all the sequenced variants.

Examples of quantitative annotations are annotation principal components that summarize epigenetic,
conservation or protein-function scores, transformed to the PHRED scale.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
