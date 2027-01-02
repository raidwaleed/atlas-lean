# Linear-time tree-child network containment

This page concerns the algorithmic problem of deciding whether one semi-binary tree-child network is a subnetwork of another on the same leaves, and how fast it can be solved.

**Setting.** A network on $X$ is a rooted phylogenetic network with leaf set $X$. It is *tree-child* if it has no reticulation (a node of in-degree at least 2) whose child is a reticulation, and every tree node has a child that is a tree node or a leaf. It is *semi-binary* if every tree node has out-degree 2. The *reticulation number* $r$ of a network is its number of reticulation edges minus its number of reticulations. Reducing a cherry $(x,y)$ (where $x,y$ share a parent) deletes $x$. Reducing a reticulated cherry $(x,y)$ (where the reticulation parent $p_x$ of $x$ has the tree-node parent $p_y$ of $y$ as a parent) deletes the edge $p_yp_x$. Degree-2 vertices are then suppressed, and other pairs change nothing. A sequence *reduces* $N$ if reducing by its pairs in order leaves a single leaf below a root. A *tree-child sequence* (TCS) is a cherry-picking sequence (pairs of distinct leaves, each second coordinate occurring later as a first coordinate or as the last second coordinate) in which no leaf that occurs as a first coordinate occurs as a second coordinate later. It is *minimal* for $N$ if it reduces $N$ and each of its pairs changes the network it is applied to. $N'$ is a *subnetwork* of $N$ if it is obtained from $N$ by deleting reticulation edges and suppressing degree-2 vertices.

**Theorem.** Given semi-binary tree-child networks $N$ and $N'$ on $X$, with $r$ the reticulation number of $N$, one can decide in time $O(|X|+r)$ whether $N'$ is a subnetwork of $N$: compute one minimal TCS of $N$ in $O(|X|+r)$ time and test whether it reduces $N'$ in time linear in its length.

## Depends on

- [Minimal cherry-picking sequences and reconstructible network classes](minimal-cherry-picking-sequences-and-reconstructible-network-classes.md)

## Proof depends on

- [Tree-child networks have tree-child sequences](tree-child-networks-have-tree-child-sequences.md)
- [TCS characterization of semi-binary subnetworks](tcs-characterization-of-semi-binary-subnetworks.md)

## Expansion

The linear bound uses constant-time detection of a reducible pair containing a given leaf and constant-time reductions.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Lemma 24, Algorithm 6 and Theorem 7 (Section 6). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
