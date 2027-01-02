# Bad computation histories over positive-delay finite timed words

Use finite timed words over a finite alphabet. Each letter follows a strictly positive
real delay, including the first delay from time zero. The timestamp of a letter is the sum
of the delays through that letter. The empty word is allowed. There is no trailing delay.

Let $P$ be a deterministic two-register Minsky program started at a designated label with
both counters zero. An instruction increments one counter or branches on whether it is zero,
decrementing it on the positive branch. A label without an instruction halts the run.

Use a finite alphabet of markers, flagged counter tokens and a closing delimiter as follows.
The possible control labels are the start label and the sources and targets in $P$.
Define $H(P)$ to be the set of words satisfying all of these conditions:

- For some integer $m\ge 1$, there are configuration markers at times $1,\ldots,m$ and
  a distinct closing delimiter at $m+1$, with no letters before the first marker or after
  the delimiter. A marker records the control label and the outgoing instruction branch,
  or halt if its label has no instruction. The labels start at the designated label and
  follow the branches. The last marker is the first one whose label has no instruction.
- The open unit interval after each marker contains only counter tokens. Each names one
  of the two counters and may carry an arrival flag, a departure flag, both or neither.
  Its counter's value in the configuration is the number of tokens naming that counter
  in the interval. The first interval has no tokens. Every test takes the branch indicated
  by the current value.
- An increment requires one arrival for its counter in the next interval. A decrement
  requires one departure for its counter in the current interval. These are the only flags:
  each required flag occurs exactly once, and a token may arrive and depart in the same
  interval.
- For each pair of consecutive configurations and each counter, let $S$ be the timestamps
  of its tokens without a departure flag in the first interval and $T$ the timestamps of
  its tokens without an arrival flag in the second. Require

    $$
    T=\{t+1:t\in S\}.
    $$

One can effectively construct a nondeterministic timed automaton $B_P$ accepting exactly
the complement of $H(P)$ among all finite timed words over this alphabet. It uses at most
two clocks, initially zero, diagonal-free guards comparing individual clocks with
nonnegative integers, and no silent transitions. Acceptance is by final state after the
last letter, or by a final start state for the empty word.

The language $H(P)$ is nonempty exactly when $P$ halts, including a halt at the initial
label. Consequently it is undecidable, given two such automata over a common alphabet,
whether the first language is included in the second, even when the first accepts every
finite timed word.

## Depends on

- [Timed automata over finite timed words](../decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The computable halting-or-unboundedness construction for deterministic two-counter machines](../../../equivalence-of-models/counter-machines/boundedness-of-deterministic-two-counter-machines.md), item 4.
- [Undecidability of halting on input zero](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Decidability is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

The history encoding, two-clock recognition result and inclusion consequence are derived
here. For context on the inclusion problem attributed to Alur and Dill:

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier,
  *Higher-dimensional timed automata for real-time concurrency*, in *Design and Verification
  of Cyber-Physical Systems: From Theory to Applications*, Lecture Notes in Computer Science
  16060, pp. 66–100, Springer, 2026, doi:10.1007/978-3-032-16855-9_4, discussion of language
  inclusion in the section on translating timed automata to HDTAs (not read; unverified).
