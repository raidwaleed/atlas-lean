# Two distinct factorizations in the split code give a solution

For dominoes with nonempty, unequal words, two distinct factorizations of the same figure imply a solution even if a factorization starts or stops inside a block.

**Lemma.** Let $P=((u_i,v_i))_{i=1}^k$ be a list of [dominoes](../../post-correspondence-problem/domino.md) over a finite ordered alphabet, with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i\ne v_i$ for every $i$. Let $X'(P)$ be its [split hooked-square code](split-hooked-square-code.md).

Suppose two nonempty sequences of members of $X'(P)$ are distinct as ordered lists of [directed figures](directed-figures-and-decipherable-directed-figur.md) up to translation. If their catenations without merging are defined and equal up to translation, then $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md). There is no restriction on the lengths or on where the sequences begin and end along the paths of the old y-figures.

## Depends on

- [The split hooked-square code of a list of dominoes](split-hooked-square-code.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Two factorizations of one figure give a solution of the list of dominoes](two-factorizations-give-a-solution.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11, arXiv:1604.02167v3, Section 4.2, p. 24 (not read; unverified), for the block convention.
- The implication for arbitrary factorizations of the split code is derived here.
