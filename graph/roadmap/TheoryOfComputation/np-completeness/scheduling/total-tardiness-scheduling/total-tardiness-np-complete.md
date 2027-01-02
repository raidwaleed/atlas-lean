# TOTAL TARDINESS is NP-complete

The TOTAL TARDINESS decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOTAL TARDINESS belongs to NP](total-tardiness-mem-np.md), and [SAT reduces to TOTAL TARDINESS](sat-dec-poly-many-one-red-total-tardines.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), TOTAL TARDINESS (1||sum T_j); Jianzhong Du and Joseph Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard" (1990).
