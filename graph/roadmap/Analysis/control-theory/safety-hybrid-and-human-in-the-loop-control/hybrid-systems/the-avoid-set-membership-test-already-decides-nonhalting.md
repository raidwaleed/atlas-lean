# The avoid-set membership test already decides nonhalting

Consider a [linear stochastic hybrid system with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
with five real variables and slopes in $\{1,2\}$. The input gives the system, a state $s$
with rational coordinates and a singleton set $B$ of locations, with integers and rationals
encoded in binary. Write $r=\Pr_s(\mathsf F B)$ for the probability of ever visiting $B$,
including at the initial state.

It is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
whether $s$ belongs to the [avoid-set](stochastic-reachability/avoid-set-of-a-hybrid-target.md)
of $B$, that is, whether $r=0$. This holds even on the outputs of the
[two-counter simulation](counter-machines-simulated-by-stochastic-hybrid-systems.md).
There the probability is either zero or one, and membership is equivalent to the
simulated machine running forever from two zero counters. No such restriction to two
probabilities is imposed on other inputs.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Avoid-set of a hybrid target](stochastic-reachability/avoid-set-of-a-hybrid-target.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Almost-sure reachability with five variables and two slopes](almost-sure-reachability-with-five-variables-and-two-slopes.md), on the simulation image
- [Two-counter machines are simulated almost surely by stochastic hybrid systems](counter-machines-simulated-by-stochastic-hybrid-systems.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- The avoid-set reduction is derived here.
