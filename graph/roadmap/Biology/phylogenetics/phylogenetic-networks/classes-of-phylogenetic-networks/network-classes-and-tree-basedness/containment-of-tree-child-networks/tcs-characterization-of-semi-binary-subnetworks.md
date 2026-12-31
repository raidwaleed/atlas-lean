# TCS characterization of semi-binary subnetworks

This page asks whether the stronger subnetwork relation between two semi-binary tree-child networks on the same leaves can be read off from the tree-child sequences of the larger network.

**Setting.** A network is *tree-child* if it has no reticulation (a node of in-degree at least 2) whose child is a reticulation, and every tree node has a child that is a tree node or a leaf. It is *semi-binary* if every tree node has out-degree 2; reticulations may have any in-degree of at least 2. Reducing a cherry $(x,y)$ (where $x,y$ share a parent) deletes $x$. Reducing a reticulated cherry $(x,y)$ (where the reticulation parent $p_x$ of $x$ has the tree-node parent $p_y$ of $y$ as a parent) deletes the edge $p_yp_x$. Degree-2 vertices are then suppressed, and other pairs change nothing. A sequence *reduces* $N$ if reducing by its pairs in order leaves a single leaf below a root. A *cherry-picking sequence* on $X$ is a sequence of ordered pairs of distinct elements of $X$ in which the second coordinate of each pair occurs as a first coordinate later in the sequence or as the second coordinate of the last pair. It is a *tree-child sequence* (TCS) if no leaf that occurs as a first coordinate occurs as a second coordinate later in the sequence. It is *minimal* for $N$ if it reduces $N$ and each of its pairs changes the network it is applied to. A class of cherry-picking networks is *reconstructible* if any two of its networks with a common minimal sequence are isomorphic. $N'$ is a *subnetwork* of $N$ if it is obtained from $N$ by deleting reticulation edges and suppressing degree-2 vertices.

**Theorem.** Let $N$ and $N'$ be tree-child networks on the same leaf set $X$ that lie in a common reconstructible class of cherry-picking networks. For semi-binary tree-child networks the same statement (again with minimal TCSs of $N$) holds with "contained in" replaced by "is a subnetwork of": if $N$ and $N'$ are semi-binary, then $N'$ is a subnetwork of $N$ if and only if every minimal TCS of $N$ reduces $N'$.

## Depends on

- [Minimal cherry-picking sequences and reconstructible network classes](minimal-cherry-picking-sequences-and-reconstructible-network-classes.md)

## Proof depends on

- [TCS characterization of tree-child containment](tcs-characterization-of-tree-child-containment.md)

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Theorem 6 (Section 5). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
