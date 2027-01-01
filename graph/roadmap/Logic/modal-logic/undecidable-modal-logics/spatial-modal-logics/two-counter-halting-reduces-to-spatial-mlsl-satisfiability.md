# Halting of two-counter machines reduces to satisfiability of spatial MLSL

There is a computable map that sends every two-counter machine $M$, given by its finite program of increments, decrements with a test for zero and halting instructions, to a formula $\varphi_M$ of spatial [MLSL](multi-lane-spatial-logic.md) whose real constants are integers, such that

$$
M\text{ halts when started with both counters at }0
\quad\Longleftrightarrow\quad
\varphi_M\text{ is satisfiable,}
$$

where satisfiable means, as on the page on [MLSL](multi-lane-spatial-logic.md), that $\varphi_M$ holds for some set of lanes $\{0,\dots,N\}$ with $N\ge1$, traffic snapshot, view, valuation and sensor function.

Here a machine is a finite list of instructions, and a formula is a syntax tree whose leaves carry natural numbers (indices of variables and lanes) and integers. Both are coded by natural numbers in a way that is computable in both directions, and the computability of the map refers to these codes.

## Depends on

- [Multi-lane spatial logic](multi-lane-spatial-logic.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for two-counter machines

## Proof depends on

None.

## Expansion

First check against Proposition 3.1 of the source and its proof that the construction there applies to the conventions of this page: machines started with both counters at $0$ and with halting instructions, formulas with integer constants, and the lanes, traffic snapshots, views and sensor functions of the page on [MLSL](multi-lane-spatial-logic.md), with the sensor function chosen with the model. Then give pages to the steps of an encoding in the manner of the Duration Calculus encoding of Zhou, Hansen and Sestoft (STACS 93), which the proof of the source adapts:

- a pattern of reserved and claimed lane segments of cars on a view of length $1$ that codes one configuration, a state and the values of the two counters;
- formulas that use the horizontal chop and the length $\ell=1$ to relate each configuration to the next one, with a check of how the matching of the cars of consecutive configurations treats increments, decrements and tests for zero;
- the two directions: a halting run gives a snapshot, a view, a valuation and a sensor function that satisfy $\varphi_M$, and every model of $\varphi_M$ contains the configurations of a halting run from zero counters;
- the computability of $\varphi_M$ from $M$.

## Remarks

The source's claims beyond the statement above. Its proof lays out each configuration horizontally in four consecutive parts of length $k$: the control state, the first counter, a delimiter and the second counter. The logic has only predicates for reserved and for claimed space, so states, counter units and delimiters are encoded by patterns of reserved, claimed and free space. The conditions on traffic snapshots rule out that several reservations of a single car stand for the units of a counter, so the encoding is spread over many cars (Section 3, proof of Proposition 3.1, pp. 13–15) (not read; unverified).

## Sources

- S. Linker and M. Hilscher, "Proof Theory of a Multi-Lane Spatial Logic", *Logical Methods in Computer Science* 11(3), 2015, paper 4, <https://doi.org/10.2168/LMCS-11(3:4)2015>; numbers from arXiv:1504.06986v2, <https://arxiv.org/abs/1504.06986v2>: Proposition 3.1 and its proof, Section 3, pp. 10–15 (not read; unverified), for a reduction of this kind.
