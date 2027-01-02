# Tripartition weights and the weighted quartet score

Let $L$ be a finite set of taxa. In an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on the leaf set $L$, every internal node $v$ has three neighbors, and the three branches at $v$ split $L$ into three nonempty parts. This is the **tripartition** $T_v$ of $v$. For two tripartitions $T$ and $T'$ of $L$ let $QI(T, T')$ be the number of [quartet trees that they both induce at the same pair](tripartition-shared-quartet-count.md).

Let $\mathcal G = (g_1, \dots, g_k)$ be a family of $k \ge 0$ unrooted binary gene trees on $L$, indexed by locus so that two loci with the same topology count twice. The **tripartition weight** (Eq. 2) of a tripartition $T$ of $L$ is

$$w(T) = \sum_{i=1}^{k} \sum_{v \in N(g_i)} QI(T, T_v),$$

where $N(g_i)$ is the set of internal nodes of $g_i$. The **weighted quartet score** of a candidate unrooted binary species tree $S$ on $L$ is the number of pairs $(i, q)$ of a locus $i$ and a four-taxon set $q$ on which $g_i$ and $S$ [induce](../quartet-support-and-determination-of-trees-by-qu/induces.md) the same quartet tree.

**Theorem.** The weighted quartet score of $S$ equals one half of the sum of $w$ over the internal nodes of $S$:

$$\sum_{v \in N(S)} w(T_v) = 2 \cdot \#\{(i, q) : g_i \text{ and } S \text{ induce the same quartet tree on } q\}.$$

## Remarks

See [Quartet trees induced by the tripartition of an internal node](quartet-trees-induced-by-the-tripartition-of-an-internal-node.md), [Pairs of internal nodes that induce a quartet tree at the same pair](pairs-of-internal-nodes-that-induce-a-quartet-tree-at-the-same-pair.md), [Tripartitions of the internal nodes of an unrooted binary tree](tripartitions-determine-the-internal-nodes-of-a-tree.md), [Internal nodes that induce a quartet tree at a given pair](internal-nodes-that-induce-a-quartet-tree-at-a-given-pair.md) and [Weighted quartet score and total quartet support](weighted-quartet-score-as-total-quartet-support.md).

The source's claims beyond the statement above.

- ASTRAL-II accumulates the matrix of the sizes of the intersections of the parts of $T$ with the parts of $T_v$ in a post-order traversal of each gene tree, so $w(T)$ costs $O(nk)$ time for $n$ taxa and $k$ genes (Algorithm 1).

## Proof sketch

Let $ab|cd$ be a quartet tree that $S$ and $g_i$ both induce. Each of the two trees has exactly one internal node whose tripartition induces $ab|cd$ at $\{a, b\}$, namely the node that the paths between $a$, $c$ and $d$ have in common, and exactly one that induces it at $\{c, d\}$. So $ab|cd$ is induced at the same pair by exactly two pairs $(u, v)$ of an internal node $u$ of $S$ and an internal node $v$ of $g_i$: the pair $\{a, b\}$ at both nodes, or the pair $\{c, d\}$ at both. A pair of nodes inducing it at different pairs contributes nothing. If $S$ and $g_i$ induce different quartet trees on a four-taxon set, then no pair of nodes induces a common one there. Hence $\sum_{u \in N(S)} \sum_{v \in N(g_i)} QI(T_u, T_v)$ is twice the number of four-taxon sets on which $S$ and $g_i$ agree. Sum over $i$.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870)
