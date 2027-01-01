# Outdegrees in Galvin's bipartite orientation

Let $M$ be a bipartite loopless multigraph, finite or infinite, with a specified bipartition $(U,D)$: each edge has one endpoint in $U$ and one in $D$. Let $\varphi$ be a proper edge coloring of $M$ with colors in $\{1,\ldots,k\}$, and let $H$ be the resulting [Galvin orientation](galvin-orientation.md) of the line multigraph of $M$ (defined there for finite $M$; the rule is the same): for each common endpoint of two distinct edges $e, f$ of $M$ with $\varphi(e) < \varphi(f)$, it has an arc from $e$ to $f$ if this endpoint is in $U$, and an arc from $f$ to $e$ if it is in $D$.

Then, for every edge $e$ of $M$, the number of edges $f$ to which $H$ has an arc from $e$ is at most $k-1$. There are only finitely many such $f$, also when $M$ is infinite, because at each of the two endpoints of $e$ every color occurs at most once. The formal statement counts them with the convention that an infinite set has $0$ elements, so this convention plays no role here. This number is the outdegree $d^+(e)$ of $e$ in $H$: if $e$ and $f$ have two common endpoints, one is in $U$ and the other in $D$, and $H$ has one arc in each direction between them. So

$$
d^+(e) \leq k-1 .
$$

In particular, if $M$ is finite and $\varphi$ has colors in $\{1,\ldots,\Delta\}$, where $\Delta$ is the [maximum degree](../../../../paths-cycles-connectivity/eulerian-circuits/max-degree.md) of $M$, then $d^+(e) \leq \Delta-1$ for every edge $e$.

## Proof sketch

Write $i=\varphi(e)$. At the endpoint in $U$, an outgoing arc leads to a color larger than $i$, giving at most $k-i$ arcs. At the endpoint in $D$, it leads to a smaller color, giving at most $i-1$. Properness allows each color at most once at a given endpoint. Summing the two bounds gives $(k-i)+(i-1)=k-1$.

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3, the two endpoint bounds for a bipartition.
- A. Blumenthal, On Galvin's Theorem and Stable Matchings, Auburn University thesis, 2016, §1.1 (König's equality) and §2.1, Lemma 2.2 (outdegree bound).

The bound for an arbitrary number $k$ of colors is derived here.
