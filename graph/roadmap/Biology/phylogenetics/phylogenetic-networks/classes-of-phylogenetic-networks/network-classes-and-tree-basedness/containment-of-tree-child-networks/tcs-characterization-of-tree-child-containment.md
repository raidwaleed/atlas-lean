# TCS characterization of tree-child containment

This page asks whether containment between two tree-child networks on the same leaves, lying in one reconstructible class, can be read off from the tree-child sequences of the larger network.

**Setting.** A network is *tree-child* if it has no reticulation (a node of in-degree at least 2) whose child is a reticulation, and every tree node has a child that is a tree node or a leaf. For leaves $x,y$ with parents $p_x,p_y$, the pair $(x,y)$ is a *cherry* if $p_x=p_y$. It is a *reticulated cherry* if $p_x$ is a reticulation and its parent $p_y$ is a tree node. Reducing a cherry deletes $x$, reducing a reticulated cherry deletes the edge $p_yp_x$, and degree-2 vertices are then suppressed. Other pairs change nothing. A sequence $S$ *reduces* $N$ if reducing $N$ by its pairs in order leaves a single leaf below a root. A *cherry-picking sequence* (CPS) on $X$ is a sequence of ordered pairs of distinct elements of $X$ in which the second coordinate of each pair occurs as a first coordinate later in the sequence or as the second coordinate of the last pair. It is a *tree-child sequence* (TCS) if no leaf that occurs as a first coordinate occurs as a second coordinate later in the sequence. A *class* of cherry-picking networks fixes one rule for adding cherries and one for adding reticulated cherries when a network is built from a CPS in reverse. A class is *reconstructible* if any two of its networks with a common minimal CPS are isomorphic. $N'$ is *contained* in $N$ if $N'$ can be obtained from $N$ by deleting reticulation edges, suppressing degree-2 vertices and contracting edges.

**Theorem.** Let $N$ and $N'$ be tree-child networks on the same leaf set $X$ that lie in a common reconstructible class of cherry-picking networks. Then

$$ N' \text{ is contained in } N \iff \text{every minimal TCS of } N \text{ reduces } N' , $$

where a cherry-picking sequence is *minimal* for $N$ if it reduces $N$ and each of its pairs changes the network it is applied to (the source writes "a CPS of $N$" for a minimal one).

## Depends on

- [Minimal cherry-picking sequences and reconstructible network classes](minimal-cherry-picking-sequences-and-reconstructible-network-classes.md)

## Proof depends on

- [Tree-child networks have tree-child sequences](tree-child-networks-have-tree-child-sequences.md)
- [Reducing minimal sequences witness containment](reducing-minimal-sequences-witness-containment.md)

## Expansion

The direction from reduction to containment holds for all cherry-picking networks in a reconstructible class. The converse fails for general cherry-picking networks: the paper exhibits a network containing a tree that no minimal sequence of the network reduces. This is where the tree-child property enters. In a TCS a leaf used as a first coordinate cannot occur later as a second coordinate, so reducing a tree-child network and any tree-child subnetwork by the same TCS keeps the subnetwork relation at every step.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Theorem 5 (Section 5); Theorem 4 (Section 4) for the counterexample in general cherry-picking networks. Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
