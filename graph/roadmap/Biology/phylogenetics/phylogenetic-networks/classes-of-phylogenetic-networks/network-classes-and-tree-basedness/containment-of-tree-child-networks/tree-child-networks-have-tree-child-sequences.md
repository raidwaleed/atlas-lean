# Tree-child networks have tree-child sequences

This page asks whether a tree-child network can always be reduced to a single leaf by a cherry-picking sequence that meets the tree-child condition. A yes places tree-child networks inside the cherry-picking framework.

**Setting.** A network on $X$ is a rooted phylogenetic network with leaf set $X$. A *reticulation* has in-degree at least 2, and a *tree node* is a non-leaf node of in-degree 1. A network is *tree-child* if it has no reticulation whose child is a reticulation (stack-free) and every tree node has a child that is a tree node or a leaf. For leaves $x,y$ with parents $p_x,p_y$, the ordered pair $(x,y)$ is a *cherry* if $p_x=p_y$. It is a *reticulated cherry* if $p_x$ is a reticulation, $p_y$ is a tree node and $p_y$ is a parent of $p_x$. Reducing a cherry deletes $x$, reducing a reticulated cherry deletes the edge $p_yp_x$, and degree-2 vertices are then suppressed. Any other pair leaves the network unchanged. For a sequence $S$ of pairs, $NS$ is the result of reducing $N$ by the pairs of $S$ in order. $S$ *reduces* $N$ if $NS$ is a single leaf below a root. A *cherry-picking sequence* (CPS) on $X$ is a sequence of ordered pairs of distinct elements of $X$ in which the second coordinate of each pair occurs as a first coordinate later in the sequence or as the second coordinate of the last pair. A CPS is a *tree-child sequence* (TCS) if no leaf that occurs as a first coordinate occurs as a second coordinate later in the sequence.

**Lemma.** Every tree-child network is reduced by some TCS.

## Depends on

- [Minimal cherry-picking sequences and reconstructible network classes](minimal-cherry-picking-sequences-and-reconstructible-network-classes.md)

## Proof depends on

None.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Lemma 16 (Section 5). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
