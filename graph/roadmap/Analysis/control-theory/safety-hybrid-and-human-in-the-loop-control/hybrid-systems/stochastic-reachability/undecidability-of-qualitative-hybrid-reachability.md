# Undecidability of qualitative hybrid reachability

Consider stochastic hybrid systems with purely continuous (atomless) time-delay laws, guards given by linear comparisons of variables and constants, and positive integer slopes for all continuous variables. Given such a system, an initial probability law $\mu$ and a measurable target $B$, neither of the following questions is decidable: is the probability $r_\mu(B)$ of ever visiting $B$ equal to one? Is it equal to zero?

The undecidability concerns descriptions that can effectively express the instances of the two-counter reduction. It does not require a coding of arbitrary probability measures.

## Depends on

- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Atomless measure](../../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

- [Two-counter halting as a zero-one reachability test](two-counter-halting-as-a-zero-one-reachability-test.md)
- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): halting from two zero counters.

## Related topics

- [Almost-sure reachability with five variables and two slopes](../almost-sure-reachability-with-five-variables-and-two-slopes.md) and [The avoid-set membership test already decides nonhalting](../the-avoid-set-membership-test-already-decides-nonhalting.md): the same two questions for a finitely presented class with exponential delays whose guards may combine several variables.
- [Strict rational tolerance tests on the two-point simulation image](../strict-rational-tolerance-tests-on-the-two-point-simulation-image.md): the corresponding decision problem for a fixed precision.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §3.1, Proposition 3.6 and the reduction described around it, p. 158.
