# Quartets shared by two tripartitions

Let $L$ be a finite set of taxa. A **tripartition** $A_1 \mid A_2 \mid A_3$ of $L$ consists of three nonempty parts such that each taxon lies in exactly one of them. For distinct $a, b, c, d \in L$, a tripartition **induces $ab|cd$ at the pair $\{a, b\}$** if $a$ and $b$ lie in one part and $c$ and $d$ lie in the other two parts, one in each.

**Formula** (Eq. 1). Let $T = A_1 \mid A_2 \mid A_3$ and $T' = B_1 \mid B_2 \mid B_3$ be tripartitions of $L$ and $C_{ij} = |A_i \cap B_j|$ for $i, j \in \{1, 2, 3\}$. The number $QI(T, T')$ of quartet trees that $T$ and $T'$ both induce *at the same pair* (the same two leaves grouped in one part of $T$ and in one part of $T'$), which is the number of four-taxon sets $\{a, b, c, d\}$ on which they do so, is

$$QI(T, T') = \sum_{(a, b, c) \in \mathfrak S_3} F(C_{1a}, C_{2b}, C_{3c}),$$

$$F(a, b, c) = \binom{a}{2} b c + a \binom{b}{2} c + a b \binom{c}{2},$$

where $\mathfrak S_3$ is the set of permutations of $\{1, 2, 3\}$.

## Remarks

See [Tripartition weights and the weighted quartet score](tripartition-weights-and-the-weighted-quartet-score.md).

The source's claims beyond the statement above.

- The term has the closed form $F(a, b, c) = \frac{a b c\,(a + b + c - 3)}{2}$. It follows from $\binom{a}{2} = a(a-1)/2$.
- A tripartition that induces $ab|cd$ at $\{a, b\}$ separates $c$ from $d$, so it does not induce $ab|cd$ at $\{c, d\}$.
- Grouping only by the unrooted topology would not do: $ab|c|d$ and $a|b|cd$ both lie on trees inducing $ab|cd$, yet every intersection of their parts has at most one element, so $QI = 0$.

## Proof sketch

On a four-taxon set a tripartition induces at most one quartet tree, and at one pair only: the two taxa in one part. So the quartet trees in question correspond to the four-taxon sets.

A quartet tree induced by both tripartitions at the same pair $\{a, b\}$ determines a matching of the parts of $T$ with the parts of $T'$, namely the one matching the part containing $a, b$ in $T$ with that in $T'$ and the parts containing $c$ and $d$ likewise. It takes $a, b$ from one matched intersection and one leaf from each of the other two. Conversely, such a choice of four leaves gives a quartet tree that both induce at the same pair. For one matching there are $F$ choices, with $F$ evaluated at the sizes of the three matched intersections. So the sum over the six matchings counts each such quartet tree once.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870)
