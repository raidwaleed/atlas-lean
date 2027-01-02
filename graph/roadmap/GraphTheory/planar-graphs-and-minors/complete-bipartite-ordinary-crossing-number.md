# Zarankiewicz's conjecture on the crossing number of complete bipartite graphs

A drawing of a graph places its vertices at distinct points of the plane and each edge on a curve joining its two endpoints, passing through no other vertex, such that two edges meet away from shared endpoints in only finitely many points, each a proper crossing where the two curves are transverse. A crossing point is counted once for each pair of edges crossing there. The crossing number $\operatorname{cr}(G)$ is the least number of crossings over all drawings of $G$. For positive integers $m,n$ put

$$
Z(m,n)=\left\lfloor\frac m2\right\rfloor\left\lfloor\frac{m-1}2\right\rfloor\left\lfloor\frac n2\right\rfloor\left\lfloor\frac{n-1}2\right\rfloor .
$$

Placing the $m$ vertices of one side on the $x$-axis and the $n$ vertices of the other side on the $y$-axis, split as evenly as possible on either side of the origin, and joining them by straight segments gives a drawing of $K_{m,n}$ with $Z(m,n)$ crossings, so $\operatorname{cr}(K_{m,n})\le Z(m,n)$. Zarankiewicz's crossing number conjecture asserts that no drawing does better:

$$
\operatorname{cr}(K_{m,n})=Z(m,n)\qquad\text{for all positive integers } m,n .
$$

Equality holds when $\min(m,n)\le6$ and for $K_{7,7}$, $K_{7,8}$ and $K_{7,9}$. A smallest counterexample, if one exists, has both $m$ and $n$ odd.

For the precise ordinary-drawing version use injective continuous unit-interval edge paths whose interiors avoid all vertices. Require finitely many interior intersections, no triple intersections, and local charts taking the two arcs to the coordinate axes. Count distinct spatial crossing points, including repeated crossings of the same pair. Generic balanced axis placements attain $Z(m,n)$ in this model; the matching lower bound is conjectural.

**Status.** Conjectured; open as of the Wikipedia articles *Turán's brick factory problem* retrieved on 5 October 2026 and *Crossing number (graph theory)* retrieved on 17 December 2026, which describe the general case as open.

## Depends on

- Admissible continuous graph drawing, local straightening of proper intersections, and finite spatial crossing count.

## Proof outline

*Claimed argument (from the cited openai/math material; not read; unverified).*

Build the attaining drawing with no triple intersections, and state the lower bound independently; it must allow adjacent edges to intersect and count repeated intersections of a given pair separately. Reconcile the curve model with any canonical drawing definitions before linking.

- Matching attaining drawing and general lower bound in the continuous ordinary-crossing model.

## Sources

- Wikipedia, *Turán's brick factory problem*, <https://en.wikipedia.org/wiki/Tur%C3%A1n%27s_brick_factory_problem>, retrieved 5 October 2026, introduction and sections *Upper bound* and *Lower bounds* (the conjecture, the construction and the known cases).
- Wikipedia, *Crossing number (graph theory)*, <https://en.wikipedia.org/wiki/Crossing_number_(graph_theory)>, retrieved 17 December 2026, introduction and section *Definitions* (the conjecture still unproven, drawings and crossing counts).
- [Claimed statement: `OAI.Zarankiewicz.mainTarget_proof`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BipartiteCrossing.lean#L60-L62)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/165.md)
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
