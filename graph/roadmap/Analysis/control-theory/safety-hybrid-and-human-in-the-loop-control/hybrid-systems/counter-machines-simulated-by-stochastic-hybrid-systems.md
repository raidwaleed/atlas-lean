# Two-counter machines are simulated almost surely by stochastic hybrid systems

A *two-counter machine* has finitely many control states, one of them a halting state, and in each other state one of the two instructions: add $1$ to a counter and go to a
given state; or, if a given counter is $0$, go to a given state, and otherwise subtract $1$ from it and go to a given state. It starts in an initial state with both counters $0$. This is the model of [two-register Minsky programs](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md), and $M$ *halts* if a run from the initial configuration reaches the halting state.

From a two-counter machine $M$ one can compute a [linear stochastic hybrid system with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md) with
five variables, in which all slopes are $1$ or $2$, a state $s$ of it with rational coordinates, and a location $h$, such that

$$
\Pr_s(\mathsf{F} \{h\}) = \begin{cases} 1 & \text{if } M \text{ halts,} \\ 0 & \text{if } M \text{ does not halt.} \end{cases}
$$

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Reachability tests for a stochastic hybrid system](stochastic-reachability/reachability-tests-for-a-stochastic-hybrid-system.md): the target is a whole location; visits include the initial state.

## Proof depends on

- [One counter instruction in five increasing variables](one-counter-instruction-in-five-increasing-variables.md): one copy per instruction, with separate continuations for the two branches, implements the deterministic step on every completed passage.
- [Steering a clock difference into an open interval](steering-a-clock-difference-into-an-open-interval.md): every steering call reached with a positive width finishes almost surely, even when its entry step and width are random.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the set of paths on which any one of the countably many entered calls stalls has probability zero.

## Expansion

Use the program labels as entry locations. Start at the initial label with $(r,x_1,x_2,y,z)=(0,0,0,0,1/8)$. Both counter differences are zero, so the encoding holds with equality. Replace each nonhalting instruction by its finite block, connecting each exit directly to the selected label. Use the halt label alone as $h$, with all slopes one and an unconditional self-loop. The construction is a finite substitution in the instruction table: the guards compare integer linear combinations after clearing denominators, no reset is needed, and the guards partition the whole orthant, including valuations outside the encoding.

By induction, every finite sequence of completed blocks follows the machine exactly. A visit to $h$ can occur only at a label, so a nonhalting program cannot reach it, even on a path stuck in a block. Conversely, outside the null event of a stalled call, any finite halting computation reaches $h$ in finitely many random steps. Initial halting is a visit at step zero.

## Sources

- The result is derived here.
