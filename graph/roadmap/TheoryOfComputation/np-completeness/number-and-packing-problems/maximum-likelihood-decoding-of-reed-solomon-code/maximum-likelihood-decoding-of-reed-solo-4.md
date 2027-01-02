# MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete

The decision problem MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Guruswami and Vardy (2005).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP](maximum-likelihood-decoding-of-reed-solo-4-2.md), and [SAT reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES](sat-dec-poly-many-one-red-maximum-likeli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
