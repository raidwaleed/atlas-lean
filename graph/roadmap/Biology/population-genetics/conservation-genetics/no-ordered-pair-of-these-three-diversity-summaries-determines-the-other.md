# No ordered pair of these three diversity summaries determines the other

Consider nonnegative real frequency vectors $p=(p_1,p_2,p_3)$ with $p_1+p_2+p_3=1$.
For the [three snapshot summaries](diversity-comparisons-with-600-gene-copies.md), write $H$
for heterozygosity, $A$ for allelic richness, and $R$ for retention of allele $1$, initially
rare at the reference frequencies $(1/100,99/200,99/200)$.

None of these summaries determines either of the others. For every ordered pair of distinct
summaries $F,G$ from $H,A,R$, there are frequency vectors $p,q$ such that

$$
F(p)=F(q) \qquad\text{and}\qquad G(p)\ne G(q).
$$

This holds even when every entry of both vectors must be an integer multiple of $1/600$.

These are population snapshots, with no dynamics assumed between them. Sample richness and
sample heterozygosity require a sampling model. Neither the comparisons nor geometric decay
of mean heterozygosity shows that rare alleles are lost faster. Comparing stochastic loss
times requires a model of the dynamics, initial states, a loss-time statistic, and a rule
for comparing it.

## Depends on

- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the summaries and reference frequencies.
- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md) for the common domain.
- [Population gene diversity](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/population-gene-diversity.md) for $H$.
- [Allelic richness of a frequency vector](allelic-richness.md) for $A$.
- [Retention of a specified allele](retention-of-a-specified-allele.md) for $R=R_1$ with the same label in both vectors.

## Proof depends on

- [Retention is incomparable with richness and heterozygosity](retention-is-incomparable-with-richness-and-heterozygosity.md)
- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the witnesses on the frequency grid.
- [When one summary determines another](when-one-summary-determines-another.md)

## Sources

Derived here from the four finite comparisons. No external theorem about genetic diversity is assumed.
