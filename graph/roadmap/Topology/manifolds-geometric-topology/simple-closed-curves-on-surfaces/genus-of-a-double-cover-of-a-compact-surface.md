# Genus of a connected double cover of a compact surface

Let $S$ be a compact connected orientable smooth surface of genus $g$ with $b\ge0$ boundary circles, and let $p:E\to S$ be a connected [double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md). Let $r$ be the number of boundary circles of $S$ on which the character of $p$ has the value $1$.

Then $r$ is even, and $E$ is a compact connected orientable surface with $2b-r$ boundary circles and of genus

$$
2g-1+\frac r2 .
$$

In particular a connected double cover of a closed surface of genus $g$ has genus $2g-1$. If $S$ has one boundary circle, then $r=0$, and $E$ has genus $2g-1$ and two boundary circles. The sphere and the disc have no connected double cover.

## Depends on

- [The character of a double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md)

## Proof depends on

- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md), for the boundary of $E$
- [Classification of compact surfaces](../classification-of-surfaces/classification-of-surfaces.md), for $\chi=2-2g-b$, for the genus and for a triangulation of $S$
- [A covering map is proper if and only if its fibres are finite](../../algebraic-topology/covering-spaces-and-quotient-coverings/is-proper-map-iff-finite-preimage-single.md), for the compactness of $E$
- [A covering space of a Hausdorff space is Hausdorff](../../algebraic-topology/covering-spaces-and-quotient-coverings/t2-space.md)
- [One entourage subordinate to an open cover](../../uniform-spaces/the-uniform-lebesgue-number-lemma/one-entourage-subordinate-to-an-open-cover.md), the Lebesgue number lemma, for a triangulation that is fine enough

## Proof sketch

Triangulate $S$ so finely that $p$ is trivial over each closed triangle. Then each cell of $S$ has exactly two lifts, and the lifts triangulate $E$. So the Euler characteristic doubles: $\chi(E)=2\chi(S)$. Let $\widetilde g$ be the genus of $E$.

- *No boundary.* Here $2-2\widetilde g=2(2-2g)$, so $\widetilde g=2g-1$.
- *One boundary circle.* This circle bounds $S$, so the character is $0$ on it, and there are two boundary circles above it. Here $-2\widetilde g=2(1-2g)$, so again $\widetilde g=2g-1$.

The general formula comes from the same count. Above a boundary circle of $S$ there is one circle if the character is $1$ on it, and there are two otherwise. So $E$ has $2b-r$ boundary circles.

This count assumes that a connected double cover is given; it does not show that one exists. On the sphere and the disc no loop can exchange the two sheets, so they have no connected double cover.

## Expansion

- Source check: compare the count of cells with E.77 of Paulin's notes.
- A good expansion states separately that the Euler characteristic is multiplied by the number of sheets in a finite cover of a compact triangulated surface.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=241), Orsay M1, 2025–26, E.77, pp. 241 and 250, for the count of cells in a cover. The formula with boundary circles is derived here.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for covering spaces and their classification, as background.
