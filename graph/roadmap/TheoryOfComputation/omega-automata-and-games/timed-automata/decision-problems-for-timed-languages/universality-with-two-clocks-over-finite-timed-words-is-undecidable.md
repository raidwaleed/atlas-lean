# Universality of timed automata with two clocks over finite timed words is undecidable

Fix an integer $n\ge2$, and code [timed automata over finite timed words](timed-automata-over-finite-timed-words.md), with their alphabets and rational constants, by natural numbers through a computable coding. The following problem is undecidable: given a timed automaton $\mathcal A$ with $n$ clocks over a finite alphabet $\Sigma$, does $\mathcal A$ accept every finite timed word over $\Sigma$?

Here all delays are positive, the clock constraints are diagonal-free and there are no $\varepsilon$-transitions. The problem stays undecidable for the automata with two clocks that only compare a clock with the constant $1$.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two clocks recognize the timed words that are not unit-delay runs of a channel machine](two-clocks-recognize-the-failures-of-unit-delay-runs.md)
- [Halting for deterministic channel machines is undecidable](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/halting-for-deterministic-channel-machines-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related results

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md), for timed Büchi automata on infinite timed words

## Expansion

The statement in this model and its proof are derived here; no further steps need pages.

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorem 5.2, for infinite timed words, as background.
- The statement in this form and its proof are derived here.
