# Satisfiability of spatial multi-lane spatial logic is undecidable

Whether a formula of the spatial fragment of multi-lane spatial logic holds for some set of lanes, traffic snapshot, view, valuation and sensor function is undecidable.

**Theorem (Linker and Hilscher).** Satisfiability for spatial [MLSL](multi-lane-spatial-logic.md) is undecidable: there is no algorithm that decides, given a formula built from $\bot$, equations between terms, the atoms $\mathit{re}(c)$ and $\mathit{cl}(c)$, implication, quantification and the horizontal and vertical chop operators, whether some set of lanes $\{0, \ldots, N\}$ with $N \ge 1$, traffic snapshot $TS$ over these lanes, view $V$, valuation $\nu$ and sensor function $\Omega$ satisfy it. The lane set and the sensor function are chosen with the model. Formulas are finite objects here: the real constants $r$ of terms are rational numbers.

## Remarks

The source's claims beyond the statement above.

- *Length alone.* The fragment that uses the length term $\ell$ but not the width term $\omega$ is already undecidable (remark after Theorem 3.2, p. 15).
- *EMLSL.* For the full logic EMLSL, which adds modalities for snapshot transitions, the source gives a labelled natural deduction system and proves it sound (Section 4, p. 15, and Theorem 4.5, p. 21).

How many lanes a model needs depends on how the control states are encoded. The source's reduction encodes them by numbers of lanes, so the lane set $\{0, \ldots, N\}$ has to grow with the machine. It is enough to take $N$ at least the number of control states. In the remark after Theorem 3.2 the source describes another encoding, which uses markers on a single lane and so does not need the width term $\omega$. This concerns only the encoding, not the lane sets that the theorem allows.

Satisfiability for EMLSL is undecidable as well. The formulas of spatial MLSL are the EMLSL formulas without transition modalities, so an algorithm for EMLSL would also decide the spatial fragment.

## Expansion

The reduction from halting of two-counter machines started with both counters at $0$ has a page, listed under Proof depends on, and the step from it to the statement is short. That page states the reduction and names the steps of its proof, which are still to expand; the source's Proposition 3.1 and its proof (Section 3, pp. 10–15) are the place to start.

## Depends on

- [Multi-lane spatial logic](multi-lane-spatial-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): undecidability of halting from zero counters.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): transfer along the reduction.
- [Halting of two-counter machines reduces to satisfiability of spatial MLSL](two-counter-halting-reduces-to-spatial-mlsl-satisfiability.md): the reduction.

## Sources

- S. Linker and M. Hilscher, "Proof Theory of a Multi-Lane Spatial Logic", *Logical Methods in Computer Science* 11(3), 2015, paper 4, <https://doi.org/10.2168/LMCS-11(3:4)2015>; numbers from arXiv:1504.06986v2, <https://arxiv.org/abs/1504.06986v2>: Theorem 3.2 (Section 3, p. 15) and the remark following it; Section 3, pp. 11–13, whose formulas use only lane numbers, $0$, $1$ and integer multiples of the part length $k$, which may be $1$, for the rational constants; Section 4, p. 15, and Theorem 4.5, p. 21, for the remark on EMLSL.
