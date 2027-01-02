# The size trade-off between pushdown automata and deterministic finite automata

Let $\Gamma$ be a finite alphabet with at least two letters. Consider [pushdown automata](../pushdown-automata/pda.md) $P$ over the input alphabet $\Gamma$ with a finite set of states and a finite stack alphabet, and let $L(P)$ be the [language accepted by $P$](../pushdown-automata/accepts.md) by empty stack. Let the *size* $|P|$ be the number of states plus the number of stack symbols plus the sum of $1 + |u|$ over all transitions of $P$, where $u$ is the list of stack symbols that the transition pushes and $|u|$ is its length.

Then for every computable function $f \colon \mathbb{N} \to \mathbb{N}$ there is such a pushdown automaton $P$ for which $L(P)$ is a [regular language](../../regular-languages-and-finite-automata/regular-languages.md) and every [deterministic finite automaton](../../regular-languages-and-finite-automata/dfa.md) that accepts $L(P)$ has more than $f(|P|)$ states.

## Expansion

For a deterministic Turing machine $M$ consider the word $v$ that lists the configurations of its run on the empty word, every second one reversed, coded over $\Gamma$; it exists if and only if $M$ halts. One can compute from $M$ a pushdown automaton $P_M$ that accepts all words over $\Gamma$ except $v$ if $M$ halts, and all words over $\Gamma$ if $M$ does not halt: it guesses an error in the form of the word, in the first or the last configuration, or in a step from one configuration to the next, and the last kind of error is checked with the stack. In both cases $L(P_M)$ is regular. If $M$ halts, a deterministic finite automaton for $L(P_M)$ has at least $|v| + 2$ states. If the number of states were always at most $f(|P_M|)$ for some choice of the automaton, one could decide whether $M$ halts by running it for $f(|P_M|)$ steps. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Meyer and Fischer for the theorem that the economy of description by pushdown automata or context-free grammars over finite automata has no recursive bound, compare the statement with it, in particular the measure of size and the alphabet, and give the place.

## Depends on

- [Pushdown automaton](../pushdown-automata/pda.md)
- [Language accepted by a pushdown automaton](../pushdown-automata/accepts.md)
- [Regular languages](../../regular-languages-and-finite-automata/regular-languages.md)
- [Deterministic automata on words](../../regular-languages-and-finite-automata/dfa.md)

## Proof depends on

- [Halting on the empty word is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word-is-undecidable.md)

## Sources

- A. R. Meyer and M. J. Fischer, "Economy of description by automata, grammars, and formal systems", in: *12th Annual Symposium on Switching and Automata Theory*, IEEE, 1971 (not read; unverified).
