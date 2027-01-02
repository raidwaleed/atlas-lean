# The median heuristic for one-sided two-layer crossing minimisation

Let $G$ be a finite bipartite simple graph whose edges join vertices of $U$ to vertices of $W$, and let the vertices of $U$ be placed in a fixed order at the positions $1, 2, \dots, |U|$. For a linear order $\sigma$ of $W$, a *crossing* is a pair of edges $\{u, w\}$ and $\{u', w'\}$, with $u, u' \in U$ and $w, w' \in W$, such that $u$ comes before $u'$ and $w'$ comes before $w$. Let $\operatorname{cr}(\sigma)$ be the number of crossings.

For a vertex $w \in W$ with $d \ge 1$ neighbours, at the positions $p_1 < p_2 < \cdots < p_d$, let its *median* be $p_{\lceil d/2 \rceil}$. Let $\sigma$ be a linear order of $W$ in which the vertices that have a neighbour come in nondecreasing order of their medians and, among vertices with the same median, those of odd degree come before those of even degree. Other ties are broken in any way, and vertices without a neighbour may be anywhere. Then

$$\operatorname{cr}(\sigma) \le 3 \, \min_{\rho} \operatorname{cr}(\rho),$$

where the minimum is over all linear orders $\rho$ of $W$.

In particular, if some order of $W$ has no crossing, then $\sigma$ has none.

## Expansion

The number of crossings is a sum over the pairs of vertices of $W$, and the contribution of a pair $\{v, w\}$ depends only on which of the two comes first. So it is enough to show that the order of each pair in $\sigma$ gives at most three times as many crossings of its edges as the opposite order. If $v$ comes before $w$ in $\sigma$, about half of the neighbours of $v$ are at or to the left of its median, and about half of the neighbours of $w$ are at or to the right of its median; these make enough crossings in the opposite order. When the medians are equal, their common neighbour needs a separate count, and there the rule for odd and even degrees is used. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Eades and Wormald's article for the performance bound of the median heuristic, compare the statement with it, the choice of the median and the rule for ties included, and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Eades and N. C. Wormald, "Edge crossings in drawings of bipartite graphs", *Algorithmica* 11(4) (1994), 379–403, [doi:10.1007/BF01187020](https://doi.org/10.1007/BF01187020) (not read; unverified).
