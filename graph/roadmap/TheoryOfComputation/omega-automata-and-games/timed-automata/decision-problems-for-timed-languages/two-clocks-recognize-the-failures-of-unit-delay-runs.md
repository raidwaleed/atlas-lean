# Two clocks recognize the timed words that are not unit-delay runs of a channel machine

Let $\mathcal S$ be a [deterministic channel machine](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/deterministic-channel-machines.md) with the finite set $M$ of messages, and let $\Sigma=\{m!,m?:m\in M\}$. Read a [finite timed word](timed-automata-over-finite-timed-words.md) $t_1.a_1\cdots t_n.a_n$ over $\Sigma$ as the sequence $(a_1,\tau_1),\dots,(a_n,\tau_n)$ with the times $\tau_i=t_1+\dots+t_i$.

One can compute from $\mathcal S$ a timed automaton $\mathcal A_{\mathcal S}$ over $\Sigma$ with two clocks, in which every clock constraint is a Boolean combination of comparisons of a single clock with the constant $1$, such that $\mathcal A_{\mathcal S}$ accepts a finite timed word if and only if the sequence is not a [unit-delay run](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delay-runs-of-channel-machines.md) of $\mathcal S$.

Consequently $\mathcal A_{\mathcal S}$ accepts every finite timed word over $\Sigma$ if and only if $\mathcal S$ has no halting computation.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Deterministic channel machines](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/deterministic-channel-machines.md)
- [Halting computations of channel machines as runs with unit delays](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delay-runs-of-channel-machines.md)

## Proof depends on

- [Halting computations of channel machines as runs with unit delays](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delay-runs-of-channel-machines.md), for the last sentence

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
