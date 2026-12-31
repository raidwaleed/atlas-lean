# Unavoidability for bounded lower and upper timing parameters

Given a parametric timed automaton $A$ and a set $T$ of target locations,
AF-emptiness asks whether the following set is empty:

$$
\{v:\text{every maximal run of }v(A)\text{ visits }T\}.
$$

Valuations assign nonnegative rationals within the specified bounds.
Clocks start at zero. Delays are nonnegative and must respect the
invariant throughout. A maximal run has infinitely many edges or admits
no further edge after any legal delay. In particular, finite deadlocked
runs count, and there is no time-divergence requirement.

**AF-emptiness is undecidable for closed bounded L/U parametric timed
automata**, already with three clocks, two parameters and a single target.
Both parameters may range over $[0,1]$, one occurring only in lower
bounds and the other only in upper bounds. All clock comparisons in
this restriction may be non-strict. Equivalently, no algorithm decides
whether some valuation makes the target unavoidable.

The result also holds for open bounded L/U automata with both intervals
$(0,1]$, and for bounded PTAs, bounded integer-points PTAs and
integer-points PTAs. An integer-points PTA requires every nonempty
reachable symbolic state to contain a point with integer clock and
parameter values. Here a symbolic state collects the valuations and
clock values reachable along a fixed finite edge sequence, allowing a
final legal delay. The parameter search is still over rationals. Extra
clocks and parameters may be left unused.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md), for bounded and open intervals, separated lower and upper parameters and AF-emptiness.
- [The integer-points convention](ef-universality-of-parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), using an effective encoding of the finite automaton and target set.

## Proof depends on

- [The three-clock gate](a-closed-three-clock-gate-forcing-two-positive-equal-parameters.md)
- [Deadline simulation of counter instructions](deadline-simulation-of-counter-instructions-with-three-clocks.md)
- [Two-register Minsky programs](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Universality of two-counter machines](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) and [undecidability of halting](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Prime-exponent simulation by two counters](../../../turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)
- [Transfer of decidability along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- Monotonicity of the integer floor and its compatibility with translation by integers, for integer points of reachable symbolic states.

## Expansion

Separate the finite halting computation from the two ways a nonhalting
computation can avoid the target: infinite simulation and deadlock on
overflow. The integer-points property concerns all feasible finite edge
sequences, not just faithful computations at equal parameters.

## Related topics

- [EF-emptiness](ef-emptiness-of-closed-bounded-parametric-timed.md) asks for a run reaching the target. Unlike AF-emptiness, it is decidable for L/U automata.
- [Finite clock regions](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/clock-regions/regions-finite-index.md) and [region bisimulation](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/region-bisim.md), for ordinary reachability with zero delay allowed.

## Sources

- É. André, D. Lime and O. H. Roux, [*Reachability and liveness in parametric timed automata*](<https://doi.org/10.46298/lmcs-18(1:31)2022>), *Logical Methods in Computer Science* 18(1), article 31, 2022, arXiv:2004.09171v4, Theorem 5.1 (not read; unverified) for closed bounded L/U automata, Corollary 5.2 (not read; unverified) for open bounded L/U automata and Corollary 5.3 (not read; unverified) for integer-points and bounded PTAs. The reduction and its extensions are derived here.
