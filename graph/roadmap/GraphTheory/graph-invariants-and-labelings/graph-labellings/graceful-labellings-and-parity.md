# Graceful labellings and Rosa's parity condition

Let $G$ be a finite simple graph with vertex set $V$, possibly empty, and with $m \ge 0$ edges. A *graceful labelling* of $G$ is an injective map $f \colon V \to \{0, 1, \dots, m\}$ such that the numbers $|f(u) - f(v)|$ for the edges $uv$ of $G$ are exactly $1, 2, \dots, m$, each of them for one edge. The graph $G$ is *graceful* if it has a graceful labelling.

If every vertex of $G$ has even degree and $G$ is graceful, then $m \equiv 0$ or $m \equiv 3 \pmod 4$.

## Expansion

Let $f$ be a graceful labelling. The integer $|f(u) - f(v)|$ has the same parity as $f(u) + f(v)$. So the sum of the differences over all edges has the same parity as the sum of $f(u) + f(v)$ over all edges $uv$. In the last sum each $f(v)$ occurs as often as the degree of $v$ says, so this sum is even. The sum of the differences is $1 + 2 + \dots + m = m(m + 1)/2$, and this is even only if $m \equiv 0$ or $m \equiv 3 \pmod 4$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Rosa for the labellings called $\beta$-valuations and for the condition on Eulerian graphs, compare the statement with it, in particular whether connected graphs are meant, and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Edge-graceful graph](../edge-graceful-labelings/is-edge-graceful.md), a different notion in which the edges are labelled

## Sources

- A. Rosa, "On certain valuations of the vertices of a graph", in *Theory of Graphs (International Symposium, Rome, July 1966)*, Gordon and Breach, New York, and Dunod, Paris, 1967, 349–355 (not read; unverified).
