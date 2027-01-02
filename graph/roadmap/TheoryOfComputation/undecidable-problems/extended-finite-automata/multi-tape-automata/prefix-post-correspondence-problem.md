# The prefix Post correspondence problem

Let $(u_1,v_1),\ldots,(u_n,v_n)$ be a list of [dominoes](../../post-correspondence-problem/domino.md) over an alphabet $B$, that is, of pairs of words over $B$.
The *prefix Post correspondence problem* (prefix PCP) asks whether there are two nonempty index words
$i_1\cdots i_m$ and $j_1\cdots j_k$ over $\{1,\ldots,n\}$ such that one is a prefix of the other and

$$
u_{i_1}\cdots u_{i_m} = v_{j_1}\cdots v_{j_k}.
$$

Such a pair of index words is a *solution* of the list. Indices may repeat, and the two index words may be equal. The prefix
condition concerns the indices; the [top word](../../post-correspondence-problem/top.md) of the first sequence of dominoes must equal the
[bottom word](../../post-correspondence-problem/bottom.md) of the second. The empty list of dominoes has no solution.

## Remarks

The source's claims beyond the statement above. The *instances* of the problem are the lists over a finite alphabet $B$ with
[both words nonempty](../../post-correspondence-problem/nonempty-words.md) in every pair.

The question above makes sense without these two conditions.

## Sources

- T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape automata*, MFCS 2014, LNCS 8634,
  pp. 352–364. [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), §2.2, p. 3, definition before Lemma 2.3.
