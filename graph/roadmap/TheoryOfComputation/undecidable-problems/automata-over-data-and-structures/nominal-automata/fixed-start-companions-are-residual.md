# The fixed-start companions are residual

Let $\mathcal A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) with $\Sigma\ne\emptyset$, and let $\mathcal A_1$ and $\mathcal A_2$ be its [fixed-start companions](fixed-start-companions-of-a-nominal-automaton.md). Every state of either automaton has an [anchor](anchors-in-nominal-automata.md) of length one:

- in both automata, $\diamond$ is an anchor for $s$, and $\overline q$ is an anchor for each $q\in Q$;
- in $\mathcal A_2$, every letter of $\Sigma$ is an anchor for $\top$.

In particular, $\mathcal A_1$ and $\mathcal A_2$ are residual.

The hypothesis $\Sigma\ne\emptyset$ matters only for $\top$, which has no anchor when $\Sigma=\emptyset$.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Fixed-start companions of a nominal automaton](fixed-start-companions-of-a-nominal-automaton.md)
- [Anchors in nominal automata](anchors-in-nominal-automata.md)

## Proof depends on

None.

## Sources

The anchors above are derived here from the linked definitions.
