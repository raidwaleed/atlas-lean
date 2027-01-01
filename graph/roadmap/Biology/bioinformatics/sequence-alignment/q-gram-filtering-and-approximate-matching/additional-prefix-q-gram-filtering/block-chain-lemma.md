# Block-chain lemma for edit-distance neighbours

(Shimizu and Tsuda 2011.)
Let `ℓ, d, b ∈ ℕ` and let `w : Fin b → ℕ` be the widths of `b` consecutive blocks of the
positions `0, …, ℓ - 1`, so `w 0 + ⋯ + w (b - 1) = ℓ`, block `i` starting at position
`q i = w 0 + ⋯ + w (i - 1)` (blocks and positions numbered from `0`, widths `0` allowed).
Strings are lists over a type with a Boolean equality test that agrees with equality, `D(s, t)`
is their unit-cost edit distance (`editDistance`), and `s`, `t` are neighbours when
`D(s, t) ≤ d`. Patterns and matching with offsets are `Pattern` and `Pattern.Matches`, and an
offset `r ∈ ℤ` is bounded when `-⌊d / 2⌋ ≤ r ≤ ⌊d / 2⌋`.

1. (The block-chain lemma.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, some pattern
   `X` of length `b - d` matches `s` with all offsets `0` and `t` with bounded offsets.
2. So, if `b > d`, for strings `S 0, …, S (n - 1)` of length `ℓ`, every pair `(i, j)` with
   `D(S i, S j) ≤ d` shares such a pattern, which matches `S i` with all offsets `0` and `S j`
   with bounded offsets.
3. (Pruning.) For lists `S 0, …, S (n - 1)`, if a pattern `X` of length `b - d` matches `S i`
   with all offsets `0` and `S j` with bounded offsets, where `i ≠ j`, then for every `k ≤ b - d`
   the pattern of the first `k` blocks of `X` and their words matches two lists `S i₁` and `S i₂`
   with `i₁ ≠ i₂`, each with bounded offsets, and some `S i₀` with all offsets `0`: pruning the
   patterns matched by fewer than two lists, or by none with all offsets `0`, loses no such
   pair.
4. (Banded verification.) For lists `s`, `t` with `|s| = ℓ`, the banded edit distance
   `bandedEditDistance s t d`, which fills the diagonal band of width `2 d + 1` of the
   edit-distance table, returns `min(D(s, t), d + 1)` with exactly `(ℓ + 1)(2 d + 1)` operations,
   so its value is at most `d` exactly when `D(s, t) ≤ d`; and `(ℓ + 1)(2 d + 1) ≤ 6 d ℓ` when
   `d ≥ 1` and `ℓ ≥ 1`.
5. (Canonical matches.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, exactly one pair
   `(y, p)` with `y : Fin (b - d) → Fin b` and `p : Fin (b - d) → ℤ` is their canonical match
   (`IsCanonicalMatch`). For all lists `s`, `t` and all such `y`, `p`, the check
   `canonicalCheck` charges at most `b + (d + 1)(b + ℓ)` operations, and when `(y, p)` is a match
   of `s` and `t` (as in `IsCanonicalMatch`) it returns `true` exactly when `(y, p)` is
   canonical; and `b + (d + 1)(b + ℓ) ≤ 5 d ℓ` when every block has positive width and `d ≥ 1`.
6. (Affine gap costs.) Let `A` be an alignment of lists `s`, `t` of length `ℓ`, and `γo, γe ∈ ℝ`.
   Let `g` and `g'` be the numbers of columns of `A` that pair a gap with a letter and a letter
   with a gap, `gₑ` its number of gap columns (`gapColumns`), `gₒ` its number of gap openings
   (`gapOpenings`) and `f` its number of columns pairing two different letters. Then `g = g'`,
   `gₑ = 2 g`, and `gₒ ≥ 2` when `g > 0`. If `γo ≥ 0` and the affine gap cost
   `affineCost γo γe A = f + gₒ γo + gₑ γe` is at most `d`, then
   `2 g γe ≤ d - 2 γo` when `g > 0`. If moreover `γe ≥ 1` and `b > d`, some pattern of length
   `b - d` matches `s` with all offsets `0` and `t` with offsets `p` such that
   `|p m| ≤ max(0, ⌊(d - 2 γo) / (2 γe)⌋)` for every `m`, and `p = 0` when `g = 0`.

## Remarks

The source turns the lemma into an all-pairs search (Sections 2.1–2.2). By the lemma, every neighbour pair is found among pairs sharing such a pattern, one member at zero offset. Patterns are enumerated depth-first by extending one block at a time, grouping strings with equal block contents by radix sort and pruning when fewer than two strings remain or none matches at zero offset; candidate pairs are verified by computing a diagonal band of width $2d + 1$ of the edit-distance matrix in $O(d\ell)$ time. Duplicate reports are suppressed without memory by keeping only the **canonical** match, the occurrence $(y, p)$ that is lexicographically smallest (blocks first, then offsets); deciding whether a given match is canonical takes $O(d\ell)$ time.

**The conditions in item 6.** The source's Eq. (3) has no condition on $\gamma_o$ or $\gamma_e$. For an alignment of cost at most $d$, item 6 gives the bound $2g\gamma_e\le d-2\gamma_o$ when $\gamma_o\ge0$ and $g>0$, and the pattern of $b-d$ blocks when $\gamma_o\ge0$ and $\gamma_e\ge1$; for $g=0$ all offsets are $0$. The two examples below are derived here. They lie outside these conditions and do not touch what item 6 states.

- Cheap extensions, with $\gamma_e<1$, can leave fewer than $b-d$ matching blocks: with $\gamma_o = 1$, $\gamma_e = 1/10$, $d = 3$ and $b = 12$ blocks of width $1$, the strings $0^5 1^7$ and $1^7 2^5$ have an alignment of cost $2\gamma_o + 10\gamma_e = 3$, with two gap openings and five gaps in each string, yet no pattern of $b - d = 9$ blocks matches the first at zero offset and the second at any offsets, as only the seven blocks holding a $1$ can match; this although $b$ exceeds $\max(d, \lfloor d/(\gamma_o + \gamma_e) \rfloor) = 3$, the bound the source asks of the number of blocks.
- Negative opening costs, with $\gamma_o<0$, can invalidate the bound of the number of gaps: with $\gamma_o = -1$, $\gamma_e = 1$ and $d = 0$, aligning $aaa$ with itself as $a{-}a{-}a$ over ${-}a{-}aa$ has $g = 2$, four gap openings and cost $0$, but $2g\gamma_e = 4 > 2 = d - 2\gamma_o$.

## Proof sketch

For item 1. Fix an optimal alignment of $s$ and $t$ with $M$ matches, $f$ mismatches and $g$, $g'$ gap symbols in $s$ and $t$. Counting letters gives $\ell = M + f + g' = M + f + g$, so $g = g'$, and $g + g' \le d$ gives $g = g' \le \lfloor d/2 \rfloor$. Hence every aligned letter of $s$ sits within $\lfloor d/2 \rfloor$ positions of its partner in $t$. The alignment has at most $d$ edit operations, each touching at most one block of $s$, so at least $b - d$ blocks of $s$ contain no edit and are copied exactly, contiguously, into $t$ at a shift in $[-\lfloor d/2 \rfloor, \lfloor d/2 \rfloor]$. Those blocks, with their contents, form the required pattern.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2 (Theorem 1), Sections 2.1–2.2 and Section 2.3 (Eq. (3), which the source states without the conditions `γo ≥ 0` and `γe ≥ 1`).
