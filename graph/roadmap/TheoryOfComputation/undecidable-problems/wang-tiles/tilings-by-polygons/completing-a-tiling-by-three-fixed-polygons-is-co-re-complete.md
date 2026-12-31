# Completing a partial tiling by three fixed polygons is co-RE-complete

For some three fixed polygons, deciding whether a given finite set of placed tiles extends to a tiling of the plane is
co-RE-complete.

**Theorem (Demaine and Langerman).** In the sense of [polygon tilings](polygon-tilings-and-computable-polygons.md), there
are three fixed simple polygons for which deciding whether a given finite set of placed tiles can be completed to a plane
tiling is co-RE-complete.

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

- [Wang tiles reduce to signed free Wang tiles used with rotations](wang-tiles-reduce-to-signed-free-wang-tiles.md), to pass to signed tiles
- [Three nice polygons simulate signed free Wang tiles](three-nice-polygons-simulate-wang-tiles.md), the construction of the three polygons
- [Tiling the plane with computable polygons is in co-RE](tiling-by-computable-polygons-is-in-co-re.md), for membership in co-RE when the placed tiles form a patch
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions

## Expansion

A good expansion adds, each from a source that proves it, pages for: the property that the construction of three polygons
from Wang tiles carries placed Wang tiles to placed copies of the wheel with the same completions; a fixed set of Wang
tiles whose completion problem is co-RE-hard, such as Robinson's 36 tiles; and membership in co-RE of completing an
arbitrary finite set of placed tiles, beyond the connected patches.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39): Corollary 1.4 and Corollary 1.6 with the paragraph before it (Section 1, pp. 39:2–39:3), and Corollaries 3.7 and 3.9 with Theorem 3.6 (Section 3.5, pp. 39:9–39:10). These locators are recorded for this result together with [tiling the plane with three given polygons](three-polygon-tiling-is-undecidable.md).
