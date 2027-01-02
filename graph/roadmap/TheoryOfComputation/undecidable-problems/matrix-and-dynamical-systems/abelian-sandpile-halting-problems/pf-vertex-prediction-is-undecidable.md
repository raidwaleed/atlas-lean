# Vertex prediction for periodic-plus-finite sandpiles on ℤ³ is undecidable

No algorithm decides, given a periodic configuration of chips on $\mathbb{Z}^3$ with finitely many chips added, whether the origin ever topples in the abelian sandpile process.

**Theorem.** The *p+f vertex prediction problem* for [periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md), which asks for a given p+f sandpile whether the origin topples at all, that is, whether $N(0) \ge 1$, is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), where a p+f sandpile is given by its finite data: its three periods, its values on the period box and its finite list of added chips.

## Proof sketch

The source proves Theorem 2 as follows (Sections 2, 3.2 and 4, pp. 7–11 and 15–19). Moore and Nilsson showed how to embed wires, AND gates and OR gates in sandpiles of dimension at least two, as cited in the source (not read; unverified); in dimension three, wires can also cross. Using such one-shot [fuse circuits](fuse-circuits.md), the source builds a periodic sandpile that simulates a Turing machine: one cell of the periodic pattern per tape square and time step, with the third dimension used only to let wires cross, and the finitely many added chips encoding the initial tape. Alarm wires in every cube, linked to each other and translated so that one passes through the origin, fire exactly when the machine enters a final state. Hence the origin topples if and only if the simulated machine halts, and a decision procedure for vertex prediction would decide the halting problem.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A Turing machine with final states whose halting problem is undecidable](undecidable-halting-for-turing-machines-with-final-states.md)
- [A periodic fuse circuit whose alarm wire turns on exactly when a Turing machine halts](periodic-fuse-circuit-simulating-a-turing-machine.md)
- [Periodic fuse circuits are realized by periodic-plus-finite sandpiles on ℤ³](periodic-fuse-circuits-in-sandpiles.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. The source also observes that p+f vertex prediction reduces to the halting problem (the open problem after Theorem 4, p. 27). The construction can be arranged so that a single chip is added to a periodic configuration, the fewest possible; and if the simulated machine is universal, the periodic part can be fixed once and for all and the problem stays undecidable when only the finite list of added chips is the input (Section 3.2.5, p. 18).

The problem is recursively enumerable, since a machine can simulate the sandpile and stop when the origin topples (the open-problem paragraph after Theorem 4 of the source; by Lemma 2 of the source, the origin topples in some legal toppling sequence if and only if $N(0) \ge 1$).

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Theorem 2 (Section 4, pp. 18–19) with its proof; Section 2, pp. 7–11; Section 3.1, p. 14; Section 3.2, pp. 15–18.
