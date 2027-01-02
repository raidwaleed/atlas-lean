# Anisimov's theorem on groups with regular word problem

Let $G$ be a [group](../group-basics/group.md) and let $A$ be a finite set with a map $a \mapsto \overline{a}$ from $A$ to $G$. For a word $w = a_1 \cdots a_n$ over $A$ put $\overline{w} = \overline{a_1} \cdots \overline{a_n} \in G$, with $\overline{w} = 1$ for the empty word. Suppose that every element of $G$ is $\overline{w}$ for some word $w$ over $A$. The *word problem* of $G$ with respect to $A$ is the language

$$W = \{ w : w \text{ is a finite word over } A \text{ and } \overline{w} = 1 \}.$$

Then $W$ is a [regular language](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) if and only if $G$ is finite.

## Expansion

If $G$ is finite, then the automaton with the elements of $G$ as states, the initial and only accepting state $1$ and the transitions from $g$ to $g\overline{a}$ accepts exactly $W$. Conversely, let a deterministic automaton with finitely many states accept $W$, and suppose that two words $w$ and $w'$ lead from the initial state to the same state. Choose a word $u$ with $\overline{u} = \overline{w}^{-1}$. Then $wu \in W$, so $w'u \in W$, and hence $\overline{w} = \overline{w'}$. So $G$ has at most as many elements as the automaton has states. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Anisimov's article for the theorem on groups with regular word problem, compare the statement with it, in particular the condition on the generators, and give the place.

## Depends on

- [Group](../group-basics/group.md)
- [Free monoid of finite words](../semigroups-and-monoids/free-monoids-and-words/free-monoid-of-finite-words.md)
- [Regular languages](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Deterministic automata on words](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Language of a deterministic automaton](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)

## Sources

- A. V. Anisimov, "Group languages", *Cybernetics* 7 (1971), 594–601 (not read; unverified).
- D. E. Muller and P. E. Schupp, "Groups, the theory of ends, and context-free languages", *Journal of Computer and System Sciences* 26 (1983), 295–310 (not read; unverified).
