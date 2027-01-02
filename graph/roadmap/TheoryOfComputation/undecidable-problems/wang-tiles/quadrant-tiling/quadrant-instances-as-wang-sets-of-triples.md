# Quadrant instances as Wang sets of triples

Let $(T,H,V)$ be a [quadrant tiling instance](quadrant-tiling-problem.md), and let $W$ be the set of [Wang tiles](../wang-tiles-and-valid-tilings.md) with colours in $T$ of the form $w(a,b,c)$, with west and south colour $a$, east colour $b$ and north colour $c$, for the triples $(a,b,c)\in T^3$ with $(a,b)\in H$ and $(a,c)\in V$.

1. If $\tau$ solves $(T,H,V)$, then $\sigma(i,j)=w\bigl(\tau(i,j),\tau(i+1,j),\tau(i,j+1)\bigr)$ defines a placement $\sigma\colon\mathbb N\times\mathbb N\to W$ that matches along every internal north and east edge.
2. If $\sigma\colon\mathbb N\times\mathbb N\to W$ matches along every internal north and east edge, then $\tau(i,j)$, the west colour of $\sigma(i,j)$, solves $(T,H,V)$, and $\sigma$ is obtained from $\tau$ as in item 1.
3. Hence $W$ admits a valid tiling of $\mathbb Z^2$ if and only if $(T,H,V)$ has a solution.

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

- [A Wang set tiles the plane exactly when it tiles the quadrant](a-wang-set-tiles-the-plane-iff-it-tiles-the-quadrant.md): for item 3, applied to the finite set $W$, whose quadrant instance is solved exactly by the placements of items 1 and 2.
- A tile $w(a,b,c)$ is determined by its colours, and its west and south colours agree by the construction of $W$, both being $a$; this is not a general property of Wang tiles (plain text).

## Expansion

- Formalize the correspondence and the equivalence.

## Sources

- The result is derived here.
