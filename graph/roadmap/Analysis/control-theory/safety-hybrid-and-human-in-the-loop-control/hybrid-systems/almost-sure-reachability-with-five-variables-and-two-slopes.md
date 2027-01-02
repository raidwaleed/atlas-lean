# Almost-sure reachability with five variables and two slopes

An input consists of a [linear stochastic hybrid system with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md),
an initial state $s$ with rational coordinates and a singleton set $B$ of target locations.
The system has five real variables, each with slope in $\{1,2\}$ at every location.
Use the finite binary encoding of the integers and rationals in the description.
Write $r=\Pr_s(\mathsf F B)$ for the probability of visiting $B$ initially or after
some finite number of steps.

It is [undecidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
whether $r=1$. This remains undecidable on the image of any fixed effective
[two-counter simulation](counter-machines-simulated-by-stochastic-hybrid-systems.md)
with the following guarantee: from a machine started with both counters zero, the map
computes an instance with $r=1$ if the machine halts and $r=0$ if it runs forever.
A decision procedure need only halt and answer correctly on the generated instances.
There is no time bound on the visit or on the simulated run.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Two-counter machines are simulated almost surely by stochastic hybrid systems](counter-machines-simulated-by-stochastic-hybrid-systems.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for undecidability of halting from zero counters
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- The undecidability result is derived here from the stated simulation and zero-counter halting results.
