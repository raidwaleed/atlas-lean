# Harmonious labellings of cycles

Let $G$ be a finite simple graph with $m \ge 1$ edges. On this page a *harmonious labelling* of $G$ is an injective map $f$ from the vertices of $G$ to the residue classes $\mathbb{Z}/m\mathbb{Z}$ such that the $m$ sums $f(u) + f(v) \in \mathbb{Z}/m\mathbb{Z}$ for the edges $uv$ of $G$ are all different.

For $n \ge 3$ let $C_n$ be the [cycle graph](../../graph-families-and-operations/cycle-graphs-on-a-finite-cyclic-vertex-set/the-simple-cycle-graph-on-n-vertices.md) with $n$ vertices, which has $n$ edges. Then $C_n$ has a harmonious labelling if and only if $n$ is odd.

## Expansion

Let $f$ be a harmonious labelling of $C_n$. Since $C_n$ has $n$ vertices and $n$ edges, the labels of the vertices, and also the sums for the edges, run through all elements of $\mathbb{Z}/n\mathbb{Z}$, each of them once. Let $s$ be the sum of all elements of $\mathbb{Z}/n\mathbb{Z}$. Every vertex lies on two edges, so the sum of the edge sums is $2s$, and it is also $s$. Hence $s = 0$, that is, $n$ divides $n(n - 1)/2$, and $n$ is odd. Conversely, let $n$ be odd, and give the vertices the labels $0, 1, \dots, n - 1$ in the order of the cycle. The sums for the edges are the classes of $2i + 1$ for $i = 0, 1, \dots, n - 1$, and they are different because $2$ is invertible modulo $n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Graham and Sloane for the definition of harmonious graphs, which may have a special rule for trees, and for the theorem on cycles, compare the statement with it and give the place.

## Depends on

- [The simple cycle graph on n vertices](../../graph-families-and-operations/cycle-graphs-on-a-finite-cyclic-vertex-set/the-simple-cycle-graph-on-n-vertices.md)

## Proof depends on

None.

## Sources

- R. L. Graham and N. J. A. Sloane, "On additive bases and harmonious graphs", *SIAM Journal on Algebraic and Discrete Methods* 1 (1980), 382–404 (not read; unverified).
