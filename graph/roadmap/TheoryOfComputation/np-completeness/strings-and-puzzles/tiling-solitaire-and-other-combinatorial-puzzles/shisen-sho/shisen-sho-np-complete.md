# GENERALIZED SHISEN-SHO is NP-complete

The GENERALIZED SHISEN-SHO decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED SHISEN-SHO belongs to NP](shisen-sho-mem-np.md), and [SAT reduces to GENERALIZED SHISEN-SHO](sat-dec-poly-many-one-red-shisen-sho.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. Iwamoto, Y. Wada and K. Morita, "Generalized Shisen-Sho is NP-Complete", IEICE Transactions on Information and Systems E95-D(11) (2012), 2712-2715, doi:10.1587/transinf.E95.D.2712.
