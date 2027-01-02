# PARALLEL MACHINES WITH DEADLINES is NP-complete

The PARALLEL MACHINES WITH DEADLINES
decision problem belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL MACHINES WITH DEADLINES belongs to NP](parallel-machines-deadlines-mem-np.md), and [SAT reduces to PARALLEL MACHINES WITH DEADLINES](sat-dec-poly-many-one-red-parallel-machi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PARALLEL MACHINE SCHEDULING WITH DEADLINES.
