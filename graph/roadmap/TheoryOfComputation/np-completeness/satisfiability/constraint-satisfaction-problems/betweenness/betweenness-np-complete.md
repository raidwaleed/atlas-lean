# BETWEENNESS is NP-complete

The [BETWEENNESS](betweenness-dec.md) decision problem belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a natural number $n$ and a finite list $T$ (possibly empty) of triples $(a, b, c)$ of pairwise distinct elements of $\{0, \dots, n-1\}$. Question: is there a linear ordering of $\{0, \dots, n-1\}$ in which, for every triple $(a, b, c)$ in $T$, $b$ lies strictly between $a$ and $c$ (either $a < b < c$ or $c < b < a$ in the ordering)?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [BETWEENNESS belongs to NP](betweenness-mem-np.md), and [SAT reduces to BETWEENNESS](sat-dec-poly-many-one-red-betweenness.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BETWEENNESS; Jaroslav Opatrný, "Total ordering problem", SIAM Journal on Computing 8 (1979), 111-114.
