# Guibas–Sharir–Sifrony bound on a single face of an arrangement of arcs

A single face of an arrangement of n Jordan arcs, any two of which meet in at most s points, has complexity bounded by a Davenport–Schinzel function of order s plus two.

**Theorem (Guibas, Sharir and Sifrony, 1989).** Let $s \ge 0$ be fixed and let $\Gamma$ be a set of $n \ge 1$ Jordan arcs (subsets of the plane homeomorphic to $[0, 1]$) such that any two arcs meet in at most $s$ points. The *vertices* of the arrangement $\mathcal{A}(\Gamma)$ are the arc endpoints and the pairwise intersection points, its *edges* are the connected components of the arcs minus the vertices, and its *faces* are the connected components of $\mathbb{R}^2 \setminus \bigcup \Gamma$. There is a constant $C_s$ such that, for every face $f$, the number of vertices and edges of $\mathcal{A}(\Gamma)$ contained in the boundary of $f$ is at most $C_s\, \lambda_{s+2}(2n)$, where $\lambda_{s+2}(m)$ is the maximum length of an $(m, s + 2)$ Davenport–Schinzel sequence. In particular, a single face in an arrangement of $n$ line segments, any two of which meet in at most one point, has $O(n\, \alpha(n))$ vertices and edges.

## Expansion

The boundary of $f$ may have several connected components, for instance when $f$ is unbounded or has holes. An arc meeting the closure of $f$ contributes to only one boundary component, so the arcs split into disjoint groups of sizes $n_1, \dots, n_r$. Since $\sum_i \lambda_{s+2}(2n_i) \le \lambda_{s+2}(2n)$ by superadditivity, it suffices to treat one component, with its own $n_i$ arcs in place of $n$. Traverse it with $f$ on the left and record the sequence of *oriented arcs*: each arc $\gamma$ has two sides, $\gamma^+$ and $\gamma^-$. At a free endpoint of $\gamma$ on $\partial f$, a vertex of degree one (for instance where $\gamma$ ends in the interior of the closure of $f$), the traversal turns around the endpoint onto the other side of $\gamma$. At an endpoint that lies on other arcs it continues along the next edge, in the cyclic order around this vertex, that bounds $f$, and so it may change to another arc, as at the corners of a triangle formed by three segments. The bound for this component, $O(\lambda_{s+2}(2n_i))$, is due to Guibas, Sharir and Sifrony. Its proof has to use the order in which the portions of each oriented arc follow each other along the arc, not just the place where the boundary walk starts. For the arcs $A = \{y = 1 - x^2\}$ and $B = \{y = 0\}$ over $-2 \le x \le 2$, which meet in $s = 2$ points, the walk around the unbounded face reads $A^+ B^+ B^- A^+ B^- B^+ A^+ A^- B^+ A^-$, with $A^+$ directed to the right and $B^+$ to the left. Here $A^+$ and $B^+$ alternate six times around the circle, so wherever the circular sequence is cut, an alternation of length $s + 4$ is left. The walk meets the portions of an oriented arc in their order along the arc only up to a cyclic shift. So cut the circular sequence anywhere, and give each oriented arc two symbols, one for its portions before the break in this order and one for those after it. A topological argument using the connectivity of $f$ and the at most $s$ common points of two arcs, tangencies included, then shows that the new sequence, over at most $4n_i$ symbols and with repeated neighbours merged, contains no alternation of length $s + 4$, so its length is at most $\lambda_{s+2}(4n_i) = O(\lambda_{s+2}(2n_i))$. (For arcs in general position no two neighbours are equal, and each edge of the walk gives one entry.) Summing over the components gives $O(\lambda_{s+2}(2n))$; for segments ($s = 1$) this is $O(n\, \alpha(n))$ by the order-three bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Jordan arcs and the face structure of their arrangements, including faces with several boundary components
- Superadditivity of $\lambda_s$, used to sum over boundary components
- Oriented arcs (two sides per arc) and the traversal of a boundary component around arc endpoints
- The topological alternation argument that bounds the boundary sequence, with the portions of each oriented arc taken in their order along the arc, by a Davenport–Schinzel sequence of order $s + 2$

## Depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Arrangement of lines](../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Arrangement of lines](../arrangements-and-duality/arrangement-of-lines.md)
- [Superadditivity of Davenport–Schinzel lengths](superadditivity-of-davenport-schinzel-lengths.md)

## Sources

- L. J. Guibas, M. Sharir and S. Sifrony, "On the general motion-planning problem with two degrees of freedom", *Discrete & Computational Geometry* 4 (1989), 491–521, [https://doi.org/10.1007/bf02187744](https://doi.org/10.1007/bf02187744) (single-face theorem).
