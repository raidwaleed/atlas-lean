# Minimum size of a universal planar point set

**Question as posed (TOPP 45).** Call a set $S$ of points in the plane $n$-universal if every planar graph with $n$ vertices has a straight-line, crossing-free drawing whose vertices lie at distinct points of $S$. What is the minimum size of an $n$-universal set as a function of $n$, and in particular is it $O(n)$?

For each $n\in\mathbb N$, write

$$
u(n)=\min\{\,|S|: S\subseteq\mathbb R^2\text{ is finite and }n\text{-universal}\,\}.
$$

For $S$ to qualify, each planar simple graph $G$ on $\{0,\ldots,n-1\}$ (empty for $n=0$) must admit an injection $p:V(G)\to S$. The segments joining the images of adjacent vertices must meet one another only at shared endpoints, and no vertex may lie in the interior of an edge.

The question $u(n)=O(n)$ asks whether there are a real constant $C>0$ and a threshold $n_0\in\mathbb N$ such that $u(n)\le Cn$ for all $n\ge n_0$.

## Depends on

- [Universal point set for planar graphs](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/is-universal-point-set.md): the admissible sets of sites.
- [Straight-line planar embedding](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/is-straight-line-planar-embedding.md): the conditions on each placement.
- [Planar graphs have subquadratic universal point sets](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/exists-subquadratic-universal-point-set-2.md): existence of a finite $n$-universal set for every $n$.
- [Eventual domination by one constant](../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md): the meaning of $O(n)$ as $n\to\infty$.

## Proof depends on

The question does not assume an answer.

## Remarks

One set of sites must serve all graphs of the given order; the placement of the vertices on that set is allowed to depend on the graph.

## Sources

- [The Open Problems Project, problem 45](https://topp.openproblem.net/p45).
