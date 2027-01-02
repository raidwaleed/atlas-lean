# Krasnoselskii's theorem on star-shaped compact sets

Let $n \ge 1$, and let $S$ be a nonempty compact subset of $\mathbb{R}^n$. For $x, y \in \mathbb{R}^n$ let $[x, y]$ be the segment from $x$ to $y$, which is $\{x\}$ if $x = y$. Suppose that for any $n + 1$ points $x_0, \dots, x_n$ of $S$, which need not be different, there is a point $y \in S$ with $[x_i, y] \subseteq S$ for all $i$ with $0 \le i \le n$.

Then $S$ is star-shaped: there is a point $p \in S$ with $[x, p] \subseteq S$ for all $x \in S$.

## Expansion

For $x \in S$ let $V_x$ be the set of all $y \in S$ with $[x, y] \subseteq S$. It is compact, and so is its convex hull. By the assumption, in which points may be repeated, any at most $n + 1$ of these convex hulls have a common point. By Helly's theorem every finite number of them have a common point, and by compactness all of them have a common point $p$. Suppose that $[x, p]$ is not contained in $S$ for some $x \in S$. Then there are a point $v \in S \cap [x, p]$ and a point $u \in [v, p]$, different from $v$, such that no point of $[v, u]$ other than $v$ lies in $S$. Choose a point $w \in [v, u]$, different from $v$, whose distance from $v$ is less than the distance from $u$ to $S$. Let $w_0 \in [w, u]$ and $s \in S$ be points at the smallest possible distance. Then $w_0$ is different from $s$ and from $u$. As $s$ is a point of $S$ nearest to $w_0$, no point $y$ of $V_s$ satisfies $(y - s) \cdot (w_0 - s) > 0$. So $(p - s) \cdot (w_0 - s) \le 0$, because $p$ is in the convex hull of $V_s$. As $w_0$ is the point of $[w, u]$ nearest to $s$ and is not $u$, one has $(u - w_0) \cdot (s - w_0) \le 0$, and so $(p - w_0) \cdot (s - w_0) \le 0$. Together these inequalities give $|w_0 - s|^2 \le 0$, which is a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Krasnoselskii and in the book of Valentine for the criterion for a compact set to be star-shaped, compare the statement with them and give the places.

## Depends on

- [The kernel of a star-shaped set](kernel-of-a-star-shaped-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Carathéodory's convexity theorem](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)
- [Convex hull as the smallest convex superset](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Sources

- M. A. Krasnoselskii, *Sur un critère pour qu'un domaine soit étoilé*, Matematicheskii Sbornik 19 (61) (1946), 309–310 (not read; unverified).
- F. A. Valentine, *Convex Sets*, McGraw-Hill, 1964 (not read; unverified).
