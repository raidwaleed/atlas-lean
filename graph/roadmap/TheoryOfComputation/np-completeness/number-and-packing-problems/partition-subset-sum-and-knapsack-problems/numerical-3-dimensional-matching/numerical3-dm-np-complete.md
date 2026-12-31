# NUMERICAL 3-DIMENSIONAL MATCHING is NP-complete

The decision problem NUMERICAL
3-DIMENSIONAL MATCHING belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP](numerical3-dm-mem-np.md), and [SAT reduces to NUMERICAL 3-DIMENSIONAL MATCHING](sat-dec-poly-many-one-red-numerical3-dm.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), NUMERICAL 3-DIMENSIONAL MATCHING (strongly NP-complete).
