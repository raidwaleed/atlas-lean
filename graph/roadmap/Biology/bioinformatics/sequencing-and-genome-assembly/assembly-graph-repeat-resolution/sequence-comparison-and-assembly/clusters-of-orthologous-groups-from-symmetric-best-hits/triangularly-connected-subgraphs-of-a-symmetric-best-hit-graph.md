# Triangularly connected subgraphs of a symmetric best-hit graph

**Setting.** Let $V$ be a finite set of genes, with lineage-specific in-paralogs already collapsed into single genes. A map assigns each gene to one of $g$ genomes, and each genome has at most $p$ genes. A score $s(u,w)$, valued in a linearly ordered set, rates gene $w$ against gene $u$. A gene $v$ is a *best match* of $u$ when $v$ lies in a different genome from $u$ and $s(u,w) \le s(u,v)$ for every gene $w$ of the genome of $v$; ties are not broken, so a gene can have several best matches in one genome. The *symmetric best-hit graph* $G$ is the simple graph on $V$ in which two genes are adjacent exactly when each is a best match of the other.

A *triangle* of a graph is a set of three pairwise adjacent vertices, and its edges are the three pairs of distinct members. A *triangle-path* in a graph $H$ is a sequence $T_1, \dots, T_k$ ($k \ge 1$) of triangles of $H$ such that $T_i$ and $T_{i+1}$ share exactly one edge for $1 \le i \le k-1$ and $T_i$ and $T_j$ share no edge for $j > i+1$. A subgraph $C$ of $G$ is *triangularly connected* when it is connected, so that it has at least one vertex, and for any two distinct edges $e, e'$ of $C$ there is a triangle-path in $C$ whose first triangle contains $e$ and whose last triangle contains $e'$. A *cluster of orthologous groups* (COG) is a subgraph of $G$ that is maximal, under inclusion of vertices and edges, among the triangularly connected subgraphs of $G$ and contains a triangle.

**Theorem.**

1. $G$ has a proper colouring with $g$ colours, so it is $g$-partite: its vertices split into $g$ classes with no edge inside a class.
2. $G$ has $n \le gp$ vertices, at most $\binom{g}{2}p^2$ edges and at most $\binom{g}{3}p^3$ triangles. For fixed $p$, the bounds $\binom{g}{2}p^2$ and $\binom{g}{3}p^3$ are $O(g^2)$ and $O(g^3)$ as $g \to \infty$.
3. Two distinct subgraphs of $G$ that are each maximal among the triangularly connected subgraphs of $G$ have no edge and no triangle in common.
4. Every triangle of $G$ is a triangle of exactly one COG.

## Proof sketch

The vertex bound holds because each genome contributes at most $p$ genes. An edge needs genes
from two different genomes and a triangle genes from three, which gives the edge and triangle
bounds; as $g$ grows with $p$ fixed, they are quadratic and cubic in $g$. Requiring triangles
rather than single edges guards against spurious best hits: three genes from three genomes that
are pairwise best matches can provide evidence of orthology, and a COG grows by adding triangles
that share a side with it. If two distinct maximal triangularly connected subgraphs shared an edge, their
union would still be triangularly connected (paths through the shared edge join them; taking a shortest chain removes any nonconsecutive shared edges), contradicting
maximality; this gives edge-disjointness, and since a triangle is determined by its edges, triangle
disjointness follows.

## Remarks

Section 2.1 gives bounds with one factor of $p$ for edges and triangles and discusses growth with $g$ for fixed $p$. The factors $p^2$ and $p^3$ above hold without assuming that best matches are unique. The source's EdgeSearch algorithm for finding the COGs is on [its own page](edgesearch-algorithm-for-maximal-triangularly-connected-subgraphs.md).

## Sources

- D. M. Kristensen, L. Kannan, M. K. Coleman, Y. I. Wolf, A. Sorokin, E. V. Koonin, A. Mushegian,
  "A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic
  symmetric best matches", Bioinformatics 26 (2010), Section 2.1, "Theory", <https://doi.org/10.1093/bioinformatics/btq229> (PMC2881409).
