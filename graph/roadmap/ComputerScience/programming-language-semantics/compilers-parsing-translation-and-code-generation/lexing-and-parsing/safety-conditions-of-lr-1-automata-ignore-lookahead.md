# The safety conditions of LR(1) automata ignore lookahead

Consider an LR(1) automaton for a context-free grammar with the annotations $\mathrm{pastSymbols}$ and $\mathrm{pastStates}$, and the safety conditions of the page on [soundness and safety validation of LR(1) automata](safety-validation-of-lr-1-automata.md). Its underlying nondeterministic LR(0) automaton has the same states, goto table, incoming symbols and annotations. In each state its actions are exactly those that the LR(1) automaton takes there for at least one terminal; a shift on a terminal stays a shift on this terminal. For the LR(0) automaton the conditions are read with the actions that it can take in each state.

1. The LR(1) automaton satisfies the safety conditions if and only if its underlying LR(0) automaton does. So the validator does not depend on how the automaton was constructed.
2. For finite sets of terminals, nonterminals, productions and states, given as lists with decidable equality, and for action and goto tables, incoming symbols and annotations given as finite tables, the safety conditions are decidable.

## Depends on

- [Soundness and safety validation of LR(1) automata](safety-validation-of-lr-1-automata.md)

## Proof depends on

None.

## Expansion

Compare the statement with Section 3.2 of the source.

## Sources

- J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", *ESOP 2012*, LNCS 7211, Springer, 2012, pp. 397–416, <https://xavierleroy.org/publi/validated-parser.pdf>: Section 3.1 (Theorem 1, soundness) and Section 3.2 (Theorem 2, safety, and the conditions checked by the safety validator).
