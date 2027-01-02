# The split hooked-square code reduces the Post correspondence problem to failure of numerical decipherability

A list of dominoes with nonempty, unequal words has no solution exactly when its split code is numerically decipherable. The construction is computable and gives a two-sided code over one letter.

**Lemma.** Fix a finite alphabet $A$ and an ordering of its letters. For every list $P=((u_i,v_i))_{i=1}^k$ of [dominoes](../../post-correspondence-problem/domino.md) over $A$ with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i\ne v_i$ for every $i$, the [split hooked-square code](split-hooked-square-code.md) $X'(P)$ is a two-sided code of [directed figures](directed-figures-and-decipherable-directed-figur.md) over $\{a\}$. With catenation without merging, $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md) if and only if $X'(P)$ is not numerically decipherable. This includes the empty list.

For any codings of these lists and of codes by natural numbers computable in both directions, there is a total function $F:\mathbb N\to\mathbb N$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations such that $F(\langle P\rangle)=\langle X'(P)\rangle$ for every such $P$. Here $\langle\cdot\rangle$ denotes the respective encoding, and decoding detects numbers outside its range.

## Depends on

- [The split hooked-square code of a list of dominoes](split-hooked-square-code.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)
- [A solution gives factorizations of different lengths in the split code](solution-gives-different-factor-counts.md)
- [Two distinct factorizations in the split code give a solution](split-code-factorizations-give-a-solution.md)
- [Recursive functions are Turing-computable](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Remarks

The source's claims beyond the statement above. In its first code, which settles unique, multiset and set decipherability, the two factorizations that come from a solution have the same number of figures. So they do not show that numerical decipherability fails, and the source replaces each square by 25 squares: on one side each figure stays whole, on the other every small square is a figure of its own (Theorem 4, Section 4.2, p. 24) (not read; unverified).

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11, arXiv:1604.02167v3, Theorem 4, Section 4.2, pp. 17 and 24 (not read; unverified), for the reduction framework.
- The reduction for the specified split code is derived here.
