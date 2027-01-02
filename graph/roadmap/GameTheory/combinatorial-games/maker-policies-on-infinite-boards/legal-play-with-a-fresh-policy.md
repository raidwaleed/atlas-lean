# Disjointness and counts in legal play with a fresh policy

Let $X$ be an infinite board, let $\sigma$ be a [fresh Maker policy](fresh-maker-policies.md) on $X$, fix an integer $m\ge 1$ and let $\beta$ be a reply list that is [legal](finite-play-and-legal-reply-prefixes.md) for the play of $\sigma$ with $m$ Maker moves, with positions $M_k,B_k$ starting from $M_0=B_0=\varnothing$. Then:

- Maker's sets increase: $M_0\subseteq M_1\subseteq\dots\subseteq M_m$.
- For every complete round count $0\le k\le m-1$, the sets $M_k$ and $B_k$ are disjoint, $|M_k|=k$ and $|B_k|=k$.
- In the final position $(M_m,B_{m-1})$, $|M_m|=m$ and $M_m\cap B_{m-1}=\varnothing$.

Nothing is claimed about $B_m$, which contains the reply $\beta_{m-1}$ that legality does not test.

## Depends on

- [Fresh Maker policies](fresh-maker-policies.md)
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Fresh Maker policies](fresh-maker-policies.md): each Maker move lies outside $M_k\cup B_k$.
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md): the round recursion and the legality test $\beta_k\notin M_{k+1}\cup B_k$ for $k<m-1$, used in an induction on $k$.
- [Cardinality after inserting a new element](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-insert-of-not-mem.md): adding a cell outside a finite set raises its size by one.

## Expansion

A published source for this lemma remains to be found; until then its derivation is checked as an own result.

## Sources

- The statement and its induction on the number of complete rounds are derived here.
