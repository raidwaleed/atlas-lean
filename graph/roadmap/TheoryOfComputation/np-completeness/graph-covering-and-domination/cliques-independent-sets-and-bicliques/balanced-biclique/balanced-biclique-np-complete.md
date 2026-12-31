# BALANCED BICLIQUE is NP-complete

The decision problem BALANCED BICLIQUE belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALANCED BICLIQUE belongs to NP](balanced-biclique-mem-np.md), and [SAT reduces to BALANCED BICLIQUE](sat-dec-poly-many-one-red-balanced-bicli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BALANCED COMPLETE BIPARTITE SUBGRAPH; David S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 8 (1987).
