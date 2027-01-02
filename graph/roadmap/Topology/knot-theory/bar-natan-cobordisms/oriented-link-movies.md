# Movies of oriented link diagrams

A *movie* consists of a finite sequence $D_0,\ldots,D_m$ of regular oriented planar link diagrams and a specified transition from $D_{i-1}$ to $D_i$ for each $1\le i\le m$. A frame may be empty. A movie with no transitions is stationary.

A transition is a planar isotopy, an oriented Reidemeister move of type I, II or III, or one of the following Morse moves:

- A birth inserts a small oriented circle in an empty disk. A death removes such a circle.
- A saddle replaces two opposite sides of an embedded rectangular band by its other two sides, smoothing the corners. The band meets the diagram only in the attaching sides. The orientations must extend across the saddle, with incoming and outgoing boundary orientations opposite and equal, respectively, to the link orientations.

Each local move specifies its disk and leaves the diagram outside it fixed. An isotopy step records the motion of the diagram, not just its two end frames. All steps retain the crossing information on strands away from the move.

## Depends on

- [Regular projections](../knot-diagrams/is-regular-projection.md)
- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md)
- [Oriented Reidemeister moves](../combinatorial-link-polynomials/oriented-reidemeister-moves.md)
- [Smooth link cobordisms and elementary Morse pieces](smooth-link-cobordism.md)

## Proof depends on

None.

## Expansion

- Local diagram paths for Reidemeister moves of types I, II and III.
- Oriented attachments for the three Morse indices.
- Boundary data for concatenation.

## Sources

- J. S. Carter and M. Saito, [*Knotted Surfaces and Their Diagrams*](https://doi.org/10.1090/surv/055), Amer. Math. Soc. (1998), Chapter 2 (not read; unverified).
