# The modular decomposition tree of a finite simple graph

Let $G$ be a finite simple graph with a nonempty vertex set $V$. A *module* of $G$ is a nonempty set $M \subseteq V$ such that every vertex outside $M$ is adjacent to all vertices of $M$ or to none of them. A module $M$ is *strong* if, for every module $N$ of $G$, the sets $M$ and $N$ are disjoint or one of them contains the other.

The strong modules of $G$, ordered by inclusion, are the nodes of a rooted tree with root $V$, whose leaves are the sets $\{v\}$ with $v \in V$. The children of a strong module $M$ with at least two elements are the maximal elements among the strong modules properly contained in $M$. They form a partition of $M$ into at least two sets, and exactly one of the following holds for the induced subgraph $G[M]$:

1. $G[M]$ is disconnected, and the children of $M$ are the vertex sets of its connected components;
2. the complement of $G[M]$ is disconnected, and the children of $M$ are the vertex sets of the connected components of this complement;
3. $G[M]$ and its complement are connected, and the children of $M$ are the maximal elements among the modules of $G[M]$ other than $M$.

## Expansion

If two modules overlap, that is, if they intersect and neither contains the other, then their union and their differences are modules too. The strong modules contained in a strong module $M$ are the strong modules of $G[M]$, so it is enough to look at the root. In a disconnected graph the components are strong modules, and a proper union of two or more of them is not strong; the second case follows by complementation, which keeps the modules. If $G$ and its complement are connected, two distinct maximal proper modules that meet would have union $V$, and then $V$ would be the union of two disjoint modules, which are joined by all edges or by none: a contradiction. The same argument shows that no module overlaps a maximal proper module, so the maximal proper modules are strong. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gallai's article for the decomposition theorem, and in Habib and Paul's survey for the tree of the strong modules, compare the statement with them and give the places.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Gallai, "Transitiv orientierbare Graphen", *Acta Mathematica Academiae Scientiarum Hungaricae* 18 (1967), 25–66 (not read; unverified).
- M. Habib and C. Paul, "A survey of the algorithmic aspects of modular decomposition", *Computer Science Review* 4(1) (2010), 41–59 (not read; unverified).
