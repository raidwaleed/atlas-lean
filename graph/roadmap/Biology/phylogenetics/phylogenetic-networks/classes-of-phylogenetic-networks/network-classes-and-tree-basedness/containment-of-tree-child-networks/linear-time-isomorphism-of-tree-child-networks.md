# Linear-time isomorphism of tree-child networks

This page concerns how fast one can decide whether two semi-binary tree-child networks on the same leaf set are the same network up to relabelling their internal vertices.

**Setting.** A network on $X$ is a rooted phylogenetic network with leaf set $X$. It is *tree-child* if it has no reticulation (a node of in-degree at least 2) whose child is a reticulation, and every tree node has a child that is a tree node or a leaf. It is *semi-binary* if every tree node has out-degree 2. The *reticulation number* $r$ is the number of reticulation edges minus the number of reticulations. Two networks on $X$ are *isomorphic* if a bijection between their vertices preserves edges and fixes every leaf label.

**Theorem.** Isomorphism of two semi-binary tree-child networks on $X$ is also decidable in $O(|X|+r)$ time.

## Depends on

None.

## Proof depends on

- [Linear-time tree-child network containment](linear-time-tree-child-network-containment.md)

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Corollary 5 (Section 6). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
