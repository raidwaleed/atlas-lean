# Reticulation number of two trees and of a set of trees containing a given pair

Let $X$ be a finite set of $n\ge2$ taxa. Phylogenetic networks on $X$, the trees that they display, the reticulation number $R(\mathcal T)$ of a set $\mathcal T$ of rooted binary phylogenetic trees on $X$, rooted agreement subtrees and caterpillars are defined in [Upper bounds on the reticulation number of three trees](upper-bounds-on-the-reticulation-number-of-three-or-more-trees.md). Write $R(T,T')$ for $R(\{T,T'\})$.

*Acyclic agreement forests.* For a rooted binary phylogenetic tree $T$ on $X$, let $T_\rho$ be the tree with a new root whose two children are the root of $T$ and a new leaf $\rho$, the outgroup. For a set $B\subseteq X\cup\{\rho\}$, let $T_\rho(B)$ be the smallest subtree of $T_\rho$ that joins the leaves in $B$, and let $T_\rho|_B$ be $T_\rho(B)$ with its vertices of one child suppressed. An *agreement forest* of $T$ and $T'$ is a partition of $X\cup\{\rho\}$ into nonempty parts such that

- $T_\rho|_B$ and $T'_\rho|_B$ are the same rooted tree on $B$, for each part $B$;
- $T_\rho(B)$ and $T_\rho(B')$ have no vertex in common, and $T'_\rho(B)$ and $T'_\rho(B')$ have none, for any two different parts $B$ and $B'$.

It is *acyclic* when the following directed graph on its parts has no directed cycle: there is an arc from $B$ to a different part $B'$ when, in $T_\rho$ or in $T'_\rho$, the root of the subtree that joins $B$ lies on the path from the root of the tree to the root of the subtree that joins $B'$. A *maximum acyclic agreement forest* of $T$ and $T'$ is an acyclic agreement forest with the least number of parts, and this number is its size.

**Theorem.**

1. For all rooted binary phylogenetic trees $T$ and $T'$ on $X$, some phylogenetic network on $X$ displays both, and $R(T,T')$ is the size of a maximum acyclic agreement forest of $T$ and $T'$ minus one.
2. $R(T,T')\le n-2$ for all rooted binary phylogenetic trees $T$ and $T'$ on $X$.
3. Let $\ell_1,\dots,\ell_n$ be the taxa of $X$ in some order. Let $T$ be the caterpillar with internal vertices $v_1,\dots,v_{n-1}$, where $v_1$ is the root, the children of $v_i$ are $\ell_i$ and $v_{i+1}$ for $1\le i\le n-2$, and the children of $v_{n-1}$ are $\ell_{n-1}$ and $\ell_n$. Let $T'$ be the caterpillar that is built in the same way from the reversed order $\ell_n,\dots,\ell_1$. Then $R(T,T')=n-2$.
4. If $T$ and $T'$ have a rooted agreement subtree with $k$ taxa, then $R(T,T')\le n-k$.
5. If $n\ge5$ and $T$ is not a caterpillar, then $R(T,T')\le n-3$ for every rooted binary phylogenetic tree $T'$ on $X$.
6. For every nonempty set $\mathcal T$ of $m$ rooted binary phylogenetic trees on $X$, some phylogenetic network on $X$ displays every tree of $\mathcal T$ and has reticulation number at most $(m-1)(n-2)$.
7. If a set $\mathcal T$ of $m$ rooted binary phylogenetic trees on $X$ contains two distinct trees $T_1$ and $T_2$, then $R(\mathcal T)\le(m-2)(n-2)+R(T_1,T_2)$.

In item 6, the reticulation number of a network is the sum of $\mathrm{indeg}(v)-1$ over its reticulations $v$.

See [Upper bound on the reticulation number of many trees](upper-bound-on-the-reticulation-number-of-many-trees.md) for large sets of trees.

## Proof sketch

For item 4, let $Y$ be the taxon set of the agreement subtree. The set $Y\cup\{\rho\}$ and the $n-k$ singletons $\{x\}$ with $x\in X\setminus Y$ form an acyclic agreement forest of $T$ and $T'$ with $n-k+1$ parts, so item 1 gives $R(T,T')\le n-k$. Item 2 is the case of an agreement subtree with two taxa, since any two rooted binary trees on the same two taxa are equal.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Theorem 2.1 and Propositions 2.3–2.4 and 3.1–3.2.
