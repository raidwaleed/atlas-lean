# Pairs of internal nodes that induce a quartet tree at the same pair

Let $S$ and $T$ be [unrooted binary trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a finite set $L$ of taxa, and let $q \subseteq L$ be a set of four taxa. Consider the pairs $(u, v)$ of an internal node $u$ of $S$ and an internal node $v$ of $T$ whose tripartitions [induce a quartet tree on $q$ at the same pair](tripartition-shared-quartet-count.md): the same two taxa of $q$ lie in one part of the tripartition of $u$ and in one part of the tripartition of $v$, and for each of the two nodes the other two taxa of $q$ lie in the other two parts, one in each.

**Theorem.** If $S$ and $T$ [induce](../quartet-support-and-determination-of-trees-by-qu/induces.md) the same quartet tree on $q$, then there are exactly two such pairs $(u, v)$. Otherwise there is none.

## Proof sketch

If the tripartitions of $u$ and $v$ both induce $ab|cd$ at $\{a, b\}$, then [both trees induce $ab|cd$](quartet-trees-induced-by-the-tripartition-of-an-internal-node.md). So there is no such pair $(u, v)$ if the two trees induce different quartet trees on $q$.

Let both trees induce $ab|cd$. In each tree [exactly one internal node](internal-nodes-that-induce-a-quartet-tree-at-a-given-pair.md) induces it at $\{a, b\}$, and exactly one induces it at $\{c, d\}$. This gives one pair $(u, v)$ for $\{a, b\}$ and one for $\{c, d\}$. They are different, since a tripartition that induces $ab|cd$ at $\{a, b\}$ separates $c$ from $d$.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870) The proof is derived here.
