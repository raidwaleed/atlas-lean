# Bipartition support for a rooted binary tree as a sum over its internal nodes

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover
$X$. The trivial bipartitions of a tree are counted among its bipartitions.

Let $R$ be a rooted binary phylogenetic tree with leaf set $Y\subseteq X$. The cluster of a node is the
set of leaves at or below it. The **bipartition support** of $\mathcal T$ for $R$ is the number of pairs of an
index $i\in I$ and a bipartition $[A',B']$ of $t_i$ such that one of the two parts is $L(t_i)\cap D$ for
a cluster $D$ of $R$ and the other part contains a leaf of $R$.

An internal node of $R$ with child clusters $A_1$, $A_2$ defines the tripartition
$(A_1,A_2,Y\setminus(A_1\cup A_2))$, taken up to exchanging $A_1$ and $A_2$; its third
part is empty at the root. Let
$\mathrm{support}(A_1,A_2)$ be the number of pairs of an index $i\in I$ and a bipartition of $t_i$ such
that, for one of its two parts $U'$ with $V'$ the other part, and for one of the two orders of $A_1$
and $A_2$,

$$U'\subseteq A_1,\qquad V'\cap A_1=\emptyset,\qquad V'\cap A_2\ne\emptyset.$$

**Theorem.** The bipartition support of $\mathcal T$ for $R$ is

$$\sum_{(A_1,A_2,A_3)\in\mathrm{Trip}(R)}\mathrm{support}(A_1,A_2),$$

where $\mathrm{Trip}(R)$ is the set of the tripartitions defined by the internal nodes of $R$.

See [Bipartition support of a rooted binary tree and its unrooted version](bipartition-support-of-a-rooted-tree-and-its-unrooted-version.md)
for rooted trees with leaf set $X$.

## Proof sketch

By
[Assignment of a source bipartition to a node of a rooted binary tree](assignment-of-a-source-bipartition-to-a-node.md),
a bipartition of $t_i$ that is counted in the support for $R$ is counted in
$\mathrm{support}(A_1,A_2)$ for exactly one tripartition, and any other bipartition of $t_i$ is counted
for none. Exchanging the order of summation gives the formula.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2.1, Definition 1 and Theorem 1,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
