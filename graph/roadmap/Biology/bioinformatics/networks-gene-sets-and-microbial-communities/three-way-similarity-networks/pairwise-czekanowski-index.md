# Pairwise Czekanowski index

**Definition.** Let $I$ be a finite set of features, and let $x$ and $y$ be two count profiles on $I$: they give each feature $i$ nonnegative integers $x_i$ and $y_i$, for instance the copy numbers of a gene family in two genomes. The pairwise Czekanowski index of $x$ and $y$ is the rational number

$$C_2(x, y) = \begin{cases} \dfrac{2 \sum_{i \in I} \min(x_i, y_i)}{\sum_{i \in I} (x_i + y_i)} & \text{if } \sum_{i \in I} (x_i + y_i) > 0, \\[2ex] 0 & \text{if all counts are zero.} \end{cases}$$

In particular, for the membership indicators of two finite sets $A, B \subseteq I$, not both empty, the index is

$$S_2(A, B) = \frac{2\,|A \cap B|}{|A| + |B|},$$

the pairwise Sørensen index of $A$ and $B$.

See [Three-way Czekanowski index](czekanowski.md) and [Three-way Sørensen index](sorensen.md) for the indices of three profiles and of three sets, and [The three-quarters bound for count profiles](czekanowski-le-three-quarters.md) and [The three-quarters bound for finite sets](sorensen-le-three-quarters.md) for their bounds without a common feature.

## Depends on

None.

## Proof depends on

None.

## Remarks

The three-way indices $C_3$ and $S_3$ extend the pairwise ones, up to a constant factor: $C_3(x, y, 0) = \tfrac34 C_2(x, y)$ for the profile $0$ with no counts, and $S_3(A, B, \varnothing) = \tfrac34 S_2(A, B)$, where $S_2$ is read as $0$ for two empty sets.

When some count is positive, $1 - C_2(x, y)$ is the Bray–Curtis dissimilarity of $x$ and $y$, by the [overlap formula](../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-eq-one-sub-overlap.md). These remarks are not part of the definition.

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079, Eqs. (2)–(9). <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
