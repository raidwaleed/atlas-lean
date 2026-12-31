# Rooted non-plane tree

For two [rooted plane trees](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/plane-tree.md) $s$ and $t$, define $s\approx t$ by recursion on the number of vertices of $s$. Write $s_1,\ldots,s_k$ and $t_1,\ldots,t_l$ for the lists of child subtrees of their roots. Then $s\approx t$ holds when $k=l$ and there is a permutation $\pi$ of $\{1,\ldots,k\}$ such that $s_i\approx t_{\pi(i)}$ for every $i$. For $k=l=0$ the empty permutation is allowed. The relation $\approx$ is an equivalence relation.

A rooted non-plane (or rooted unordered) tree is an equivalence class of rooted plane trees for $\approx$.

See [Combinatorial class of rooted non-plane trees](non-plane-tree-class.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.2, convention on the order of children in a rooted non-plane tree, p. 71](https://ac.cs.princeton.edu/home/AC.pdf).
