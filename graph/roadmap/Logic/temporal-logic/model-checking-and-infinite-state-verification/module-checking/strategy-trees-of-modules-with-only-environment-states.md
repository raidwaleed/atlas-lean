# Strategy trees of a module whose states are all environment states

Let $\mathcal M$ be a [module](module-checking.md) in which every state is an environment state, let $T_{\mathcal M}$ be its computation tree, and for a node $x$ let $\mathrm{vis}(x)$ be the sequence of the classes of the states on the path from the root to $x$. A subtree of $T_{\mathcal M}$ is a set of nodes that contains the root and the parent of each of its nodes. For a set $V$ of finite sequences of classes put

$$
ST_V=\{x\in T_{\mathcal M}:\mathrm{vis}(x)\in V\}.
$$

1. Every strategy tree $ST$ of $\mathcal M$ equals $ST_V$ for $V=\{\mathrm{vis}(x):x\in ST\}$.
2. Let $V$ contain the class of the initial state, contain every nonempty prefix of each of its elements, and be such that every node $x\in ST_V$ that has children in $T_{\mathcal M}$ has a child $y$ with $\mathrm{vis}(y)\in V$. Then $ST_V$ is a strategy tree of $\mathcal M$.

So the strategy trees are the sets of nodes with prescribed sequences of visible parts, and each of them is determined by these sequences.

## Depends on

- [Module checking](module-checking.md)

## Proof depends on

None.

## Expansion

Compare the statement with the definition of strategy trees in the article cited below.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 2, in the numbering of arXiv:1106.1239v1: background, for strategy trees.
- The statement and its proof are derived here.
