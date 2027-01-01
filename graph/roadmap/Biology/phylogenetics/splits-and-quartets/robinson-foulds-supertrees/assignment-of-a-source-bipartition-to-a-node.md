# Assignment of a source bipartition to a node of a rooted binary tree

Let $X$ be a finite set of taxa and let $R$ be a rooted binary phylogenetic tree with leaf set
$Y\subseteq X$. The cluster of a node is the set of leaves at or below it; the cluster of an internal node
$v$ is the disjoint union of the clusters $A_1$, $A_2$ of its two children.

Let $t$ be an unrooted phylogenetic tree, polytomies allowed, with leaf set $L\subseteq X$, and let
$[A',B']$ be a bipartition of $t$; trivial bipartitions are included.

- $[A',B']$ **supports** $R$ when one of its two parts is $L\cap D$ for a cluster $D$ of $R$ and the
  other part contains a leaf of $R$. If $L\subseteq Y$, the condition on the other part always holds,
  since both parts of a bipartition are nonempty.
- $[A',B']$ is **assigned** to the internal node $v$ when, for one of its two parts $U'$ with $V'$ the
  other part, and for one of the two orders of the child clusters $A_1$, $A_2$ of $v$,

    $$U'\subseteq A_1,\qquad V'\cap A_1=\emptyset,\qquad V'\cap A_2\ne\emptyset.$$

**Lemma.**

1. $[A',B']$ supports $R$ if and only if it is assigned to some internal node of $R$.
2. $[A',B']$ is assigned to at most one internal node of $R$.

Whether $[A',B']$ is assigned to $v$ depends only on the child clusters $A_1$ and $A_2$ of $v$.

See [Bipartition support for a rooted binary tree as a sum over its internal nodes](bipartition-support-as-a-sum-over-internal-nodes.md)
for the count over a family of source trees.

## Proof sketch

Let $U'=L\cap D$ for a cluster $D$, and let the other part $V'$ contain a leaf of $R$. Go up from $D$
to its first ancestor $v$ whose cluster meets $V'$. Let $A_1$ be the child cluster of $v$ that
contains $D$ and $A_2$ the other one. Then $U'\subseteq A_1$, the set $V'$ misses $A_1$, and $V'$ meets
$A_2$, so the bipartition is assigned to $v$. Conversely, if $U'\subseteq A_1$ and
$V'\cap A_1=\emptyset$, then $U'=L\cap A_1$, and a point of $V'\cap A_2$ is a leaf of $R$.
This proves part 1. Part 2 uses that any two clusters of $R$ are nested or disjoint.
If both parts are of the form $L\cap D$ for clusters $D$ of $R$, then $v$ is the most recent common
ancestor of the leaves in $A'\cup B'$.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2.1, Lemma 1,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
