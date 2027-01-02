# Synchronous one-clock model checking with an existential trace followed by two universal traces

No algorithm decides the synchronous finite-word model-checking judgment for all pairs consisting of a non-singular reset-on-testing one-clock model and a closed formula $\exists\pi_a\,\forall\pi_b\,\forall\pi_c\,\psi$ with untimed matrix $\psi$.

**Setting.** Use the synchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). Each newly quantified trace must have exactly the event timestamps of every trace already assigned. The quantifier-free part is *untimed* when all its temporal intervals are $[0,\infty)$. A one-clock automaton is *non-singular* when every guard is non-singular; it is *reset-on-testing* when each transition with a nontrivial guard resets the clock.

## Proof sketch

**Reduction.** The proof reduces halting for deterministic channel machines (Brand and Zafiropulo). It adapts the construction in the proof of [the asynchronous theorem](model-checking-hypermtl-with-a-quantifier.md), not the theorem itself: the timing that the asynchronous specification expressed with history operators is moved into a one-clock model.

**The model.** The model $\mathcal A'$ keeps the channel-machine part of the asynchronous construction and adds four probe paths $p^i$ then $q^i$, for $i=1,\dots,4$. Each resets the clock $x$ at $p^i$ and tests $x\ge1$, $x\le1$, $x>1$ or $x<1$ at $q^i$. It drops the read-marker path and adds silent self-loops, so that probes can synchronise with the events of a candidate computation. In the synchronous semantics the two universally quantified traces $\pi_b$ and $\pi_c$ share their event times. A probe of kind $x\ge1$ and a probe of kind $x\le1$ that start and end at common events therefore pin a delay of exactly one time unit. Probes of kinds $x>1$ and $x<1$ rule out reads or writes not matched at distance one.

**The formula.** The untimed quantifier-free part $\psi'_1\wedge\dots\wedge\psi'_9$ uses these probes to force:

- every read $m?$ to be preceded by a write $m!$ exactly one time unit earlier;
- every write $m!$ to be followed by a read $m?$ exactly one time unit later, up to the silent events at the end of the computation.

Thus the channel machine $\mathcal S$ halts iff the model satisfies $\exists\pi_a\,\forall\pi_b\,\forall\pi_c\,\bigwedge_i\psi'_i$.

## Remarks

The source's claims beyond the statement above.

This is the restriction exhibited in the **proof of TIME Theorem 14**, not its numbered statement. The theorem states undecidability for both quantifier orders without this model restriction. The one-clock construction on this page is for the existential-first prefix only.

*Restrictions established by the proof.*
- The model uses a single clock with the guards $x\ge1$, $x\le1$, $x>1$ and $x<1$, each on a transition that resets the clock, and silent self-loops.
- The specification is an untimed LTL formula over three trace variables with prefix $\exists\forall\forall$.

The source's own summary (Table 1) classifies this model as non-singular and reset-on-testing. The prefix $\exists\forall$ is not covered: the source says that the asynchronous reduction carries over to the synchronous semantics provided the model has a single clock and one more trace quantifier may be used.

An [untimed model with a timed specification](synchronous-model-checking-hypermtl-with-an-untimed-model.md) is a different restriction.

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Halting for deterministic channel machines is undecidable](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/halting-for-deterministic-channel-machines-is-undecidable.md)
- [Halting computations of channel machines as runs with unit delays](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delay-runs-of-channel-machines.md)
- [Two one-clock probes test unit delays in the synchronous semantics](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delays-tested-by-two-one-clock-probes.md)

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, [*On Verifying Timed Hyperproperties*](https://doi.org/10.4230/LIPIcs.TIME.2019.20), TIME 2019, LIPIcs 147, article 20, §2 (synchronous truth, pp. 20:7–8); the model, guards and existential-first specification in the proof of Theorem 14, pp. 20:12–13; §5 and Table 1, pp. 20:14–15, for the clock restrictions.
- H.-M. Ho, R. Zhou and T. M. Jones, "Timed hyperproperties", *Information and Computation* 280, article 104639, 2021, doi:[10.1016/j.ic.2020.104639](https://doi.org/10.1016/j.ic.2020.104639), the journal version (not compared).
