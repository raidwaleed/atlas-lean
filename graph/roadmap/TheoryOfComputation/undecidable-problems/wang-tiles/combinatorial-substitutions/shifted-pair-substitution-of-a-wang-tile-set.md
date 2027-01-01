# The shifted-pair substitutions of a Wang tile set detect tilings of cycles

For tiles $a, b$ of a finite set of Wang tiles whose colors agree when $b$ stands to the right of $a$, a two-dimensional domino substitution on the tiles and two marked copies $a_0$ of $a$ and $b_0$ of $b$ doubles horizontal distances and moves the image of every cell of type $a_0$ one step right and that of every cell of type $b_0$ one step left; it is consistent, and it is overlapping exactly when some valid tiling of a cycle steps from $a$ to $b$ one place to the right, and the tile set tiles a cycle exactly when at least one of these substitutions is overlapping.

Let $T$ be a finite set of [Wang tiles](../wang-tiles-and-valid-tilings.md), a tile $a$ having the colors $a_N, a_E, a_S, a_W$ on its north, east, south and west edges. Tiles $a, b \in T$ *match at offset* $u \in \{\pm(1, 0), \pm(0, 1)\}$ when their colors agree on the edge that $a$ placed at the origin shares with $b$ placed at $u$: $a_E = b_W$ for $u = (1, 0)$, $a_N = b_S$ for $u = (0, 1)$, $a_W = b_E$ for $u = (-1, 0)$ and $a_S = b_N$ for $u = (0, -1)$. A *valid tiling of a cycle* by $T$ is a sequence $(p_1, a_1), \dots, (p_n, a_n)$ of positions $p_i \in \mathbb{Z}^2$ and tiles $a_i \in T$ with $n \ge 5$, $(p_n, a_n) = (p_1, a_1)$ and $p_1, \dots, p_{n-1}$ pairwise distinct, such that for every $1 \le i \le n - 1$ the step $p_{i+1} - p_i$ lies in $\{\pm(1, 0), \pm(0, 1)\}$ and $a_i$ and $a_{i+1}$ match at offset $p_{i+1} - p_i$. Tiles of the cycle that are adjacent in the plane but not consecutive in the sequence need not match.

Fix tiles $a, b \in T$ with $a_E = b_W$, and two new symbols $a_0, b_0 \notin T$ colored like $a$ and $b$ respectively, so that $a_0$ matches a tile at an offset exactly when $a$ does, and $b_0$ exactly when $b$ does. The *shifted-pair substitution* $\sigma_{a,b}$ is the two-dimensional [combinatorial substitution](combinatorial-substitutions-and-consistency.md) on the alphabet $T \cup \{a_0, b_0\}$ whose base patterns are single cells, $\sigma_{\mathrm{base}}(t) = \{[(0, 0), t]\}$ for every type $t$, and whose concatenation rules are the following, for all tiles $t, t' \in T$ such that the type of the left-hand side placed at the origin matches the type placed at the offset:

- $(t, t', (1, 0)) \mapsto (2, 0)$ and $(t, t', (0, 1)) \mapsto (0, 1)$;
- $(t, a_0, (1, 0)) \mapsto (3, 0)$, $(a_0, t, (0, 1)) \mapsto (-1, 1)$ and $(t, a_0, (0, 1)) \mapsto (1, 1)$;
- $(b_0, t, (1, 0)) \mapsto (3, 0)$, $(b_0, t, (0, 1)) \mapsto (1, 1)$ and $(t, b_0, (0, 1)) \mapsto (-1, 1)$.

There are no other rules.

**Lemma.** Let $T$ be a finite set of Wang tiles.

1. For all tiles $a, b \in T$ with $a_E = b_W$, the substitution $\sigma_{a,b}$ is a consistent domino substitution. Moreover, $\sigma_{a,b}$ is overlapping, that is, not non-overlapping, if and only if $T$ admits a valid tiling of a cycle $(p_1, a_1), \dots, (p_n, a_n)$ with $a_i = a$, $a_{i+1} = b$ and $p_{i+1} = p_i + (1, 0)$ for some $1 \le i \le n - 1$.
2. $T$ admits a valid tiling of a cycle exactly when there exist tiles $a, b \in T$ with $a_E = b_W$ such that $\sigma_{a,b}$ is overlapping.

## Proof sketch

In the source's proof (proof of Theorem 3.3, p. 8), an overlap can only occur between the images of a cell of type $a_0$ and a cell of type $b_0$. Such an overlap occurs if and only if $T$ has a valid tiling of a cycle containing the domino formed by $a$ and $b$, because the domino of $a_0$ and $b_0$ is not itself a starting pattern of a rule and its image is computed only around such a cycle.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions", *Theoretical Computer Science* 454:178–188, 2012, doi:[10.1016/j.tcs.2012.03.050](https://doi.org/10.1016/j.tcs.2012.03.050); read in arXiv:1112.1841v2 ([arXiv](https://arxiv.org/abs/1112.1841v2)), whose numbering is used: valid tilings of cycles (Section 3, p. 6); the substitution $\sigma_{a,b}$ of the proof of Theorem 3.3, with the eight rule schemes drawn there, its description as a horizontal doubling that shifts $a_0$ right and $b_0$ left, its consistency, the characterization of its overlaps and the final step over all pairs $a, b$ (Section 3.2, p. 8); its being a domino substitution (Remark 3.4, p. 8).
