# MATRIX COVER is NP-complete

The decision problem MATRIX COVER is NP-complete: it belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), p. 282, [MS13], which prints `≥ K`; the `≤ K` question is the
one its cited MAX CUT transformation proves NP-hard, as in McCulloch's discussion of MS13.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATRIX COVER (with `≤ K`) belongs to NP](matrix-cover-mem-np.md), and [SAT reduces to MATRIX COVER (with `≤ K`)](sat-dec-poly-many-one-red-matrix-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
