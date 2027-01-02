# Plane Wang tiling and unseeded quadrant tiling are many-one equivalent

Consider two decision problems: whether a finite set of Wang tiles tiles $\mathbb Z^2$ with matching edge colours, and whether a finite set of types with allowed horizontal and vertical pairs tiles $\mathbb N^2$. Neither problem prescribes a tile at the origin or requires a tile to recur.

The following maps are computable, and in each direction the input admits a tiling if and only if the output does.

- **Plane to quadrant.** For a Wang set $S$, take the same tiles as types. Allow $(s,t)\in S^2$ horizontally exactly when the east colour of $s$ equals the west colour of $t$, and vertically exactly when the north colour of $s$ equals the south colour of $t$.
- **Quadrant to plane.** For a type set $T$ with horizontal relation $H$ and vertical relation $V$, use $T$ as the colour set. Take precisely the Wang tiles with west and south colour $a$, east colour $b$ and north colour $c$ for triples $(a,b,c)\in T^3$ with $(a,b)\in H$ and $(a,c)\in V$.

Encode a Wang set as a list of distinct quadruples of natural numbers in north, east, south, west order. Encode a quadrant instance with $k$ types by $k$ and two Boolean $k\times k$ tables. The first map numbers types by list position starting at zero; the second lists tiles in lexicographic order of the triples. Use primitive recursive tuple and list codes, with malformed codes counted as no-instances and sent to the empty tile set. Empty tile sets are allowed and admit no tiling.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md): fixed orientations and matching on the integer plane.
- [The quadrant tiling problem](quadrant-tiling-problem.md): the two adjacency relations on the nonnegative lattice.
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): the machine characterization of many-one reducibility.

## Proof depends on

- [A Wang set tiles the plane exactly when it tiles the quadrant](a-wang-set-tiles-the-plane-iff-it-tiles-the-quadrant.md): correctness of the plane-to-quadrant map on well-formed codes.
- [Quadrant instances as Wang sets of triples](quadrant-instances-as-wang-sets-of-triples.md): correctness of the quadrant-to-plane map on well-formed codes.
- Decoding and re-encoding: a code is decoded to an optional list of quadruples, or to an optional triple of a number $k$ and two lists of Boolean rows, and results are encoded back, both primitive recursive (Mathlib, `Primrec.decode`, `Primrec.encode`, `Primrec.option_bind`, `Primrec.option_getD`).
- Validation: a Wang code is well formed when it decodes and its quadruples are pairwise distinct, checked by comparing every pair of positions; a quadrant code is well formed when it decodes and both tables have exactly $k$ rows, each of length $k$; these are Boolean tests over bounded lists (Mathlib, `Primrec.list_all`, `Primrec.list_range`, `Primrec.list_length`, `Primrec.list_getElem?`, `Primrec.eq`, `Primrec.ite`). Malformed inputs are sent to $(0,[\,],[\,])$, the quadrant instance with no types, or to $[\,]$, the empty Wang set.
- Plane to quadrant: with $k$ the length of the list $L$, the type $i<k$ is the $i$-th quadruple of $L$; as the quadruples are pairwise distinct, $i\mapsto L[i]$ is a bijection from $\{0,\dots,k-1\}$ onto the tile set, matching the coded types with the original tiles. The tables have entries $H[i][j]$, true when the east colour of $L[i]$ equals the west colour of $L[j]$, and $V[i][j]$, true when the north colour of $L[i]$ equals the south colour of $L[j]$, built by mapping over ranges (Mathlib, `Primrec.list_map`, `Primrec.list_range`, `Primrec.list_getElem?`, `Primrec.eq`).
- Quadrant to plane: the triples $(a,b,c)$ with $a,b,c<k$ are listed in lexicographic order by nested ranges (Mathlib, `Primrec.list_flatMap`, `Primrec.list_range`), and the filter keeps those with $H[a][b]$ and $V[a][c]$ true, read from the input tables by Boolean lookup; as the filter depends on the input, it is a primitive recursive filter-map whose test takes the input as a parameter (Mathlib, `Primrec.listFilterMap`, `Primrec.list_getD`); each kept triple gives the quadruple $(c,b,a,a)$ in north, east, south, west order, and distinct triples give distinct quadruples.
- Primitive recursive functions are computable (Mathlib, `Primrec.to_comp`).
- Malformed codes are no-instances and are sent to an empty tile set or an instance with no types, which are no-instances too, as $\mathbb Z^2$ and $\mathbb N\times\mathbb N$ are nonempty (plain text).

## Expansion

- Formalize the two reductions.

## Sources

The many-one equivalence is derived here. The following credits are for the definitions only.

For Wang tiles and valid tilings:

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005: Section 2.8 (Wang tiles, valid tilings, periodic and aperiodic tile sets, NW-deterministic tile sets, and the compactness remark).

For the quadrant instance and its solutions:

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Definition 26 (p. 750).
