# FEEDBACK ARC SET on edge digraphs is NP-complete

The decision problem [FEEDBACK ARC SET](feedback-arc-set-edge-digraph-dec.md) on edge digraphs belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here [NP-complete](../../../complexity-classes/mahaney-s-theorem/npcomplete.md) means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(outline; not compared with the source's proof)

The proof has two independent parts: [FEEDBACK ARC SET on edge digraphs belongs to NP](feedback-arc-set-edge-digraph-mem-np.md), and [SAT reduces to FEEDBACK ARC SET on edge digraphs](sat-dec-poly-many-one-red-feedback-arc-s-2.md), by a polynomial-time many-one reduction from SAT to this problem. Since SAT is [NP-complete](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md) and NP-hardness [transfers along polynomial-time many-one reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md), this polynomial-time many-one reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT8] FEEDBACK ARC SET, comment on p. 192 ("for edge digraphs [Gavril, 1977a]") (not read; unverified).
- F. Gavril, "Some NP-complete problems on graphs", Proc. 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore, MD (1977), 91-95 (not read; unverified).
- F. Harary and R. Z. Norman, "Some properties of line digraphs", Rendiconti del Circolo Matematico di Palermo 9 (1960), 161-168, doi:10.1007/BF02854581 (edge digraphs) (not read; unverified).
