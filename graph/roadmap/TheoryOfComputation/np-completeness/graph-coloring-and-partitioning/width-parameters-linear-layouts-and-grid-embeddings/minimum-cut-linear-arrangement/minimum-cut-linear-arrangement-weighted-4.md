# MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete

The decision problem MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Monien and Sudborough (1988).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP](minimum-cut-linear-arrangement-weighted-4-2.md), and [SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees](sat-dec-poly-many-one-red-minimum-cut-li-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
