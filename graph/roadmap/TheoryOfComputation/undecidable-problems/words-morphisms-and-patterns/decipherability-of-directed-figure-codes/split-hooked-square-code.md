# The split hooked-square code of a list of dominoes

Replace each square of the hooked-square code by a block of 25 squares. Keep each x-figure whole and split each y-figure into individual squares, with a different hook height at every step of its path.

Let $P=((u_i,v_i))_{i=1}^k$ be a list of [dominoes](../../post-correspondence-problem/domino.md) over a finite ordered alphabet, with [nonempty words](../../post-correspondence-problem/nonempty-words.md). Start with both parts of its [hooked-square code](hooked-square-code-of-a-domino-list.md), including the annex figures. In each part take one of the listed presentations of each figure up to translation. Use the lexicographically least list of squares, comparing the four hook heights in north, east, south, west order, then the start and end sides in the order $N,E,S,W$.

**Blocks.** Replace each square in a presentation by a $5 \times 5$ array of [directed hooked squares](directed-hooked-squares.md). Visit its cells from the middle of the old start side to the middle of the old end side. For the indicated pairs of sides the successive unit steps are

- $W$ to $E$: `NNESSSWSEENNNNEESWSSSENN`;
- $N$ to $E$: `SSSWNNNWSSSSEEEENWNNNESS`.

For opposite sides rotate the first path. For adjacent sides apply the symmetry of the array taking the second ordered pair to the required pair. These are all cases in the code. Transform only the path, not the shapes of the hooks. Each cell starts on the side it is entered from and ends on the side it leaves by, using the old start and end sides at the two ends of the path.

**Hooks.** On each side of a block repeat the old height on all five outer edges. Within each block use a fresh symbol $q_j$ on both faces of the $j$-th path edge, $1\le j\le24$, and a fresh common symbol $q$ on both faces of all remaining internal edges. Join successive blocks of the same old figure along the old path. On the middle edge of each such join replace the two facing heights by one fresh symbol specific to that join. This last rule applies only inside a single figure, never between figures.

Keep the old numbering and append the new symbols in order: first the x-part, then the y-part, within each part in lexicographic order of the chosen presentations, and within each presentation in path order of the blocks. For each block list $q,q_1,\ldots,q_{24}$ and then the symbol for its join to the next block, if any. Use the total number of symbols as the common size parameter of the new squares.

**Code.** The *split hooked-square code* $X'(P)=X'_x(P)\cup X'_y(P)$ consists of [directed figures](directed-figures-and-decipherable-directed-figur.md) over $\{a\}$, taken up to translation. In $X'_x(P)$ take the [catenation without merging](catenation-of-directed-hooked-squares.md) of the entire path of each old x-figure as one figure. In $X'_y(P)$ take every individual square on the paths of the old y-figures as a separate figure. For $k=0$ the two horizontal annex figures of each part still enter this prescription.

## Remarks

The source's claims beyond the statement above. Moczurad draws the blocks only for squares going from west to east and from north to east, says that the other kinds of squares are handled in a similar way, and writes $p, p_1, \dots, p_{24}$ for the inner hooks $q, q_1, \dots, q_{24}$ (Section 4.2, p. 24; west to east: Fig. 12, p. 25; north to east: Fig. 13, p. 26) (not read; unverified).

## Depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11, arXiv:1604.02167v3, Section 4.2, p. 24 and Figures 12 and 13, pp. 25–26 (not read; unverified), for the block convention.
- This version of the construction, including the step lists and the separate hooks between blocks of one figure, is derived here.
