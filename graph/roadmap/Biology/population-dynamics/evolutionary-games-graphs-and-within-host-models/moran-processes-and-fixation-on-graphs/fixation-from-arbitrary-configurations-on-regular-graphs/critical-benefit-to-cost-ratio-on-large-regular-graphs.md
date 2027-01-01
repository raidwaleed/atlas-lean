# Critical benefit-to-cost ratio on large regular graphs

Let $k \ge 1$. For a finite $k$-regular simple graph $G$ on $N$ vertices and a set $S$ of its vertices, the cooperators, let $(b/c)^*(S) \in [0, \infty]$ be the [critical benefit-to-cost ratio](../weak-selection-for-cooperation-from-any-configur/critical-ratio.md) of $S$. If $N > 4k$ and $0 < |S| < N$, then $(b/c)^*(S)$ is finite and

$$\left| (b/c)^*(S) - k \right| \le \frac{2k (2k - 1)}{N - 4k}.$$

Consequently, for every $\varepsilon > 0$ there is $N_0$ such that $\left| (b/c)^*(S) - k \right| < \varepsilon$ for every finite $k$-regular simple graph on $N \ge N_0$ vertices and every $S$ with $0 < |S| < N$.

See [Weak selection for cooperation from any configuration on regular graphs](weak-selection-for-cooperation-from-any-configuration-on-regular-graphs.md) for the meaning of the critical ratio.

## Remarks

Fix $k \ge 2$ and $b > c > 0$. On all sufficiently large connected $k$-regular graphs, weak selection under death–birth updating favours cooperation from every set $S$ with $0 < |S| < N$ if $b/c > k$, and from no such set if $b/c \le k$; this is the known rule $b/c > k$. In the case $b/c = k$ it holds because $(b/c)^*(S) > k$ on a connected graph with $k \ge 2$ and $N > 4k$, by the first formula of the proof sketch, in which then $Q_A > 0$. This is not part of the formal statement.

## Proof sketch

Let $A$ be the adjacency matrix. For a matrix $M$ on the vertices put $Q_M = \sum_{y \in S,\, z \notin S} M_{yz}$, and let $q = |S| (N - |S|)$. Then

$$(b/c)^*(S) - k = \frac{k (k - 1) Q_A + k Q_{A^2}}{k q - k Q_A - Q_{A^2}}$$

when the denominator is positive. Let $m$ be the smaller of $|S|$ and $N - |S|$. Since $A$ and $A^2$ have row and column sums $k$ and $k^2$, one has $0 \le Q_A \le k m$ and $0 \le Q_{A^2} \le k^2 m$, while $q \ge m N / 2$. So the denominator is at least $k m (N - 4k)/2$ and the numerator lies between $0$ and $k m \cdot k (2k - 1)$.

## Sources

- Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", *Scientific Reports* 6 (2016), 39181, Methods, *Strategic placement of cooperators for DB updating*, Proposition 8 and Lemma 9. <https://doi.org/10.1038/srep39181> (PMC5177945)
