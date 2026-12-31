# Reducing minimal sequences witness containment

Two networks on the same leaves lie in one reconstructible class. This page asks what follows for containment when a sequence that reduces the larger network also reduces the smaller one.

**Setting.** A network is *tree-child* if it has no reticulation (a node of in-degree at least 2) whose child is a reticulation, and every tree node has a child that is a tree node or a leaf. For leaves $x,y$ with parents $p_x,p_y$, the pair $(x,y)$ is a *cherry* if $p_x=p_y$. It is a *reticulated cherry* if $p_x$ is a reticulation and its parent $p_y$ is a tree node. Reducing a cherry deletes $x$, reducing a reticulated cherry deletes the edge $p_yp_x$, and degree-2 vertices are then suppressed. Other pairs change nothing. A sequence $S$ *reduces* $N$ if reducing $N$ by its pairs in order leaves a single leaf below a root. A *cherry-picking sequence* (CPS) on $X$ is a sequence of ordered pairs of distinct elements of $X$ in which the second coordinate of each pair occurs as a first coordinate later in the sequence or as the second coordinate of the last pair. It is a *tree-child sequence* (TCS) if no leaf that occurs as a first coordinate occurs as a second coordinate later in the sequence. It is *minimal* for $N$ if it reduces $N$ and each of its pairs changes the network it is applied to. Fixing one rule for adding cherries and one for adding reticulated cherries back to a network, which builds networks from a CPS in reverse, gives a *class* of cherry-picking networks. A class is *reconstructible* if any two of its networks with a common minimal CPS are isomorphic. $N'$ is *contained* in $N$ if $N'$ can be obtained from $N$ by deleting reticulation edges, suppressing degree-2 vertices and contracting edges.

**Lemma.** Let $N$ and $N'$ be tree-child networks on the same leaf set $X$ that lie in a common reconstructible class of cherry-picking networks. Then a single minimal TCS of $N$ that reduces $N'$ already witnesses containment: if some minimal TCS of $N$ reduces $N'$, then $N'$ is contained in $N$.

## Depends on

- [Minimal cherry-picking sequences and reconstructible network classes](minimal-cherry-picking-sequences-and-reconstructible-network-classes.md)

## Proof depends on

None.

## Expansion

One direction holds for all cherry-picking networks in a reconstructible class. If a minimal sequence for $N$ also reduces $N'$, then reducing both in parallel and re-attaching pairs in reverse embeds $N'$ in a refinement of $N$.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Lemma 14 (Section 4). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
