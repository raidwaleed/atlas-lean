# Bipartition support of a rooted binary tree and its unrooted version

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover
$X$. The trivial bipartitions of a tree are counted among its bipartitions.

Let $\mathcal H$ be a family of subsets of $X$, for example the clusters of a rooted binary phylogenetic
tree with leaf set $X$ (the cluster of a node is the set of leaves at or below it). Let $T$ be an
[unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
on $X$ whose bipartitions are the $[C,X\setminus C]$ with $C\in\mathcal H$ and $C\ne X$. If
$\mathcal H$ is the family of clusters of a rooted binary tree with leaf set $X$, then $T$ is called
the unrooted version of this rooted tree.

**Theorem.** The following two numbers are equal:

1. the number of pairs of an index $i\in I$ and a bipartition $[A',B']$ of $t_i$ such that
   $A'=L(t_i)\cap D$ or $B'=L(t_i)\cap D$ for some $D\in\mathcal H$;
2. the number of pairs of an index $i\in I$ and a bipartition $[A',B']$ of $t_i$ such that $T$ has a
   bipartition $[A,B]$ with $A'=L(t_i)\cap A$ and $B'=L(t_i)\cap B$.

See [Bipartition support of source trees for an unrooted binary tree](bipartition-support-of-source-trees.md)
for the second number.

## Proof sketch

The same bipartitions are counted on both sides. Let $[A',B']$ be a bipartition of $t_i$ and put
$L=L(t_i)$. If $A'=L\cap D$ with $D\in\mathcal H$, then $B'=L\setminus D$ is nonempty, so $D\ne X$, and
the bipartition $[D,X\setminus D]$ of $T$ restricts to $[A',B']$. The same argument applies to $B'$.
Conversely, a bipartition of $T$ that restricts to $[A',B']$ has a part $D\in\mathcal H$, and
$L\cap D$ is $A'$ or $B'$.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2.1, Observation 2,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
