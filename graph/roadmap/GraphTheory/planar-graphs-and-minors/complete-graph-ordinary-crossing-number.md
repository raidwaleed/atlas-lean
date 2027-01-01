# Guy's conjecture on the crossing number of complete graphs

A drawing of a graph places its vertices at distinct points of the plane and each edge on a curve joining its two endpoints, passing through no other vertex, such that two edges meet away from shared endpoints in only finitely many points, each a proper crossing where the two curves are transverse. A crossing point is counted once for each pair of edges crossing there. The crossing number $\operatorname{cr}(G)$ is the least number of crossings over all drawings of $G$. For $n\ge3$ put

$$
Z(n)=\frac14\left\lfloor\frac n2\right\rfloor\left\lfloor\frac{n-1}2\right\rfloor\left\lfloor\frac{n-2}2\right\rfloor\left\lfloor\frac{n-3}2\right\rfloor .
$$

Every complete graph $K_n$ has a drawing with $Z(n)$ crossings, so $\operatorname{cr}(K_n)\le Z(n)$. The conjecture formulated by Anthony Hill and published by Richard K. Guy in 1960, and independently by Thomas L. Saaty in 1964, asserts that no drawing does better:

$$
\operatorname{cr}(K_n)=Z(n)\qquad\text{for every integer } n\ge3 .
$$

The values of $Z(n)$ for $n=5,\dots,14$ are $1,3,9,18,36,60,100,150,225,315$. Equality is known for $n\le 12$: Saaty verified it for $n\le10$, and Pan and Richter proved it for $n=11$ and $n=12$.

**Ordinary-drawing formulation.** The claim for $n\ge3$ is that the infimum in $\mathbb N$ of the crossing counts of admissible drawings of $K_n$ equals $Z(n)$. Use distinct vertex points and injective continuous arcs for edges, with no vertex in an edge interior. There are finitely many interior intersections, each locally a pair of coordinate axes under a plane chart, and no three edge interiors meet. Count spatial crossing points, including different crossings of the same pair separately. A proof has been announced, as noted for the [good-drawing lower bound](hill-conjecture-for-complete-graph-crossing-numb/statement-holds.md). The formulation here also permits repeated crossings and crossings of adjacent edges; a lower bound for good drawings alone needs a reduction to cover these drawings. No verification of that reduction is claimed here.

**Status.** Conjectured; a proof has been announced (not refereed); not verified here.

## Depends on

- Admissible continuous drawing and finite cardinality of the set of crossings; natural infimum over possible counts.

## Expansion

*Claimed argument (from the cited openai/math material; not read; unverified).*

Separate the general ordinary-drawing normalization: for an admissible drawing, construct a polygonal, locally straight-crossing drawing with no adjacent crossings and no larger crossing count, with the same underlying graph. Then use the normalized odd-order lower bound and the even-order deletion step as parts of the complete-graph calculation.

## Proof outline

*Claimed argument (from the cited openai/math material; not read; unverified).*

Show nonemptiness of the count set before passing from an infimum to the least count. Expose the two-page realizing construction and the lower-bound reduction as distinct prerequisites, keeping the natural arithmetic at $n=3$.

## Sources

- Wikipedia, *Crossing number (graph theory)*, <https://en.wikipedia.org/wiki/Crossing_number_(graph_theory)>, retrieved 17 December 2026, section *Complete graphs and graph coloring* (the conjecture, its history, the values of $Z(n)$ and the cases $n\le12$) and section *Definitions* (drawings and crossing counts).
- [Claimed statement: `OAI.Paper170.complete_graph_crossing_number`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompleteCrossing.lean#L81-L84)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/165.md)
- [Proof of the reduction and the prerequisite interfaces](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/CompleteCrossing/Main.lean)
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
