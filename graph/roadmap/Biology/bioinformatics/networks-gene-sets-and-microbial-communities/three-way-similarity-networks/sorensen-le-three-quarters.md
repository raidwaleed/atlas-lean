# The three-quarters bound for finite sets

Let $A$, $B$ and $C$ be finite sets with $A \cap B \cap C = \varnothing$. Then their [three-way Sørensen index](sorensen.md)

$$S_3(A, B, C) = \frac32 \cdot \frac{|A \cap B| + |A \cap C| + |B \cap C| - |A \cap B \cap C|}{|A| + |B| + |C|},$$

read as $0$ when all three sets are empty, satisfies $S_3(A, B, C) \le \tfrac34$.

In particular, an index above $\tfrac34$ requires an element common to all three sets.

See [Equality at three quarters for finite sets](sorensen-eq-three-quarters-iff.md) for the sets that attain the bound.

## Proof sketch

If all three sets are empty, the index is $0$. Otherwise each element of $A \cup B \cup C$ lies in exactly one or exactly two of the sets. Let $p = |A \cap B| + |A \cap C| + |B \cap C|$ be the number of elements in exactly two of them, and $u$ the number in exactly one. Then $|A| + |B| + |C| = 2p + u > 0$, and

$$S_3(A, B, C) = \frac32 \cdot \frac{p}{2p + u} \le \frac34.$$

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079, Theorem 1. <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
