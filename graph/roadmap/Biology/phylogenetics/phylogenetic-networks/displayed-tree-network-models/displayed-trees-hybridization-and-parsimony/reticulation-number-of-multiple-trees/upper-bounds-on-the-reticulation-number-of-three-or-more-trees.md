# Upper bounds on the reticulation number of three trees

A *rooted binary phylogenetic tree* on a finite set $X$ of taxa is a finite rooted tree in which every internal vertex has exactly two children and whose leaves are labelled bijectively by $X$.

A *phylogenetic network* on $X$ is a finite directed graph without directed cycles and without parallel arcs that has a root of in-degree $0$ and out-degree at least $2$. Every other vertex is a leaf, of in-degree $1$ and out-degree $0$, a tree node, of in-degree $1$ and out-degree $2$, or a reticulation, of in-degree at least $2$ and out-degree $1$. The leaves are labelled bijectively by $X$.

A network $N$ on $X$ *displays* a rooted binary phylogenetic tree $T$ on $X$ when one can keep exactly one incoming arc at each reticulation such that the nonempty sets of taxa that lie below the vertices of $N$ along the kept arcs are exactly the sets of taxa below the vertices of $T$; here the taxon of a leaf counts as below that leaf. In other words, $T$ is what is left of $N$ after one deletes the other arcs into the reticulations, deletes repeatedly the leaves without a taxon, and suppresses the vertices with one parent and one child and a root with one child.

For a set $\mathcal T$ of rooted binary phylogenetic trees on $X$, the *reticulation number* $R(\mathcal T)$ is the least value of $\sum_v(\mathrm{indeg}(v)-1)$, summed over the reticulations $v$ of $N$, over all phylogenetic networks $N$ on $X$ that display every tree of $\mathcal T$. It is set to $0$ if there is no such network. Write $R(T_1,T_2,T_3)$ for $R(\{T_1,T_2,T_3\})$.

Two trees $T$ and $T'$ on $X$ have a *rooted agreement subtree* with taxon set $Y\subseteq X$ when the subtrees of $T$ and of $T'$ spanned by the leaves in $Y$, with their vertices of one child suppressed, are the same rooted tree on $Y$. A tree is a *caterpillar* when each of its internal vertices has a leaf among its children.

**Theorem.** Let $X$ be a finite set of $n$ taxa and let $T_1,T_2,T_3$ be rooted binary phylogenetic trees on $X$.

1. There are a constant $c \gt 0$ and a natural number $n_0$, neither of them depending on $X$ or on the trees, such that for $n\ge n_0$ some two of $T_1,T_2,T_3$ have a rooted agreement subtree with at least $c\log\log n$ taxa, and

    $$R(T_1,T_2,T_3)\le 2n-2-c\log\log n.$$

2. If $n\ge 2$ and $T_1,T_2,T_3$ are caterpillars, then $R(T_1,T_2,T_3)\le 2n-n^{1/3}-2$.
3. If $n\ge 5$, then $R(T_1,T_2,T_3)\le 2n-5$.

Here $\log$ is the natural logarithm.

See [Reticulation number of two trees and of a set of trees containing a given pair](reticulation-number-of-two-trees-and-of-sets-with-a-given-pair.md) for bounds on two trees, and [Upper bound on the reticulation number of many trees](upper-bound-on-the-reticulation-number-of-many-trees.md) for large sets of trees.

## Proof sketch

Let $n\ge2$, and suppose that two of the three trees have a rooted agreement subtree with $k$ taxa. If these two trees are distinct, then items 4 and 7 of [the theorem on two trees and on sets with a given pair](reticulation-number-of-two-trees-and-of-sets-with-a-given-pair.md) give $R(T_1,T_2,T_3)\le(n-2)+(n-k)=2n-2-k$. If they are equal, then $\{T_1,T_2,T_3\}$ has at most two elements, and item 2 there gives $R(T_1,T_2,T_3)\le n-2\le 2n-2-k$. In words, the pair is merged first, with a reticulation number of at most $n-k$, and the third tree adds at most $n-2$; for $k\ge2$ this saves $k-2$ below the bound $2(n-2)$.

So the bound in item 1 follows from an agreement subtree with at least $c\log\log n$ taxa. The source finds two trees with such a subtree by arguments of Ramsey type.

The bound in item 2 follows from an agreement subtree of two of the caterpillars with at least $n^{1/3}$ taxa. A caterpillar is a permutation of its taxa: list them by increasing distance from the root, with the two deepest taxa in either order. The restriction of the caterpillar to a nonempty set of taxa has the induced order, so the taxa of a nonempty common subsequence of two such lists are the taxon set of a rooted agreement subtree. Number the taxa by the list of $T_1$. By the theorem of Erdős and Szekeres, the lengths $p$ and $q$ of a longest increasing and a longest decreasing subsequence of the list of $T_2$ satisfy $pq\ge n$. Among the $q$ taxa of that decreasing subsequence, the list of $T_3$ has an increasing subsequence of a length $r$ and a decreasing one of a length $s$ with $rs\ge q$. The increasing subsequences are common with $T_1$, and the decreasing one of $T_3$ is common with $T_2$. Since $prs\ge n$, one of the three lengths $p,r,s$ is at least $n^{1/3}$.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Proposition 4.2, Theorem 4.3 and Propositions 4.4–4.5.
