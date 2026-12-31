# Retention is incomparable with richness and heterozygosity

Let $p=(p_1,p_2,p_3)$ range over nonnegative real frequency vectors with
$p_1+p_2+p_3=1$. Fix allele $1$, which is rare at the reference frequencies
$(1/100,99/200,99/200)$. Use the three summaries

$$
H(p)=1-\sum_{i=1}^3 p_i^2, \qquad A(p)=|\{i:p_i>0\}|, \qquad R(p)=\mathbf 1_{\{p_1>0\}}.
$$

Here $H$ is heterozygosity, $A$ is allelic richness, and $R$ records whether the same
allele $1$ is present, regardless of which alleles are rare at the snapshot.

Even the pair $(H,A)$ does not determine $R$: two frequency vectors can agree in both
heterozygosity and richness but differ in retention. Conversely, $R$ determines neither
$H$ nor $A$. Two vectors can agree in retention and differ in both other summaries.

## Depends on

- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the summaries and reference frequencies.
- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md) for the common domain.
- [Population gene diversity](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/population-gene-diversity.md) for $H$.
- [Allelic richness of a frequency vector](allelic-richness.md) for $A$.
- [Retention of a specified allele](retention-of-a-specified-allele.md) for $R=R_1$ with the same label in both vectors.

## Proof depends on

- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the pairs of snapshots involving retention.
- [When one summary determines another](when-one-summary-determines-another.md)

## Sources

Derived here from the finite comparisons. No external theorem about genetic diversity is assumed.
