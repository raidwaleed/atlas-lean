# A solution gives factorizations of different lengths in the split code

For dominoes with nonempty, unequal words, a solution gives equal catenations in the split code with at least 25 times as many bottom figures as top figures.

**Lemma.** Let $P=((u_i,v_i))_{i=1}^k$ be a list of [dominoes](../../post-correspondence-problem/domino.md) over a finite ordered alphabet, with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i\ne v_i$ for every $i$. Write $X'(P)=X'_x(P)\cup X'_y(P)$ for its [split hooked-square code](split-hooked-square-code.md).

If $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md), then there are integers $1\le m\le n$ and [directed figures](directed-figures-and-decipherable-directed-figur.md) $f_1,\ldots,f_m\in X'_x(P)$ and $g_1,\ldots,g_{25n}\in X'_y(P)$ such that both catenations without merging are defined and, up to translation,

$$
f_1\circ\cdots\circ f_m=g_1\circ\cdots\circ g_{25n}.
$$

## Depends on

- [The split hooked-square code of a list of dominoes](split-hooked-square-code.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [A solution of a list of dominoes gives two factorizations of one figure](solution-gives-two-factorizations.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11, arXiv:1604.02167v3, Section 4.2, p. 24 (not read; unverified), for the block convention.
- The factor counts for the split code are derived here.
