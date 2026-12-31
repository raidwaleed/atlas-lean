# Descendants of regular languages under monadic string rewriting systems

Let $A$ be a finite alphabet and let $R$ be a finite set of [rewriting rules](rule.md) over $A$ that is *monadic*, that is, $|l| > |r|$ and $|r| \le 1$ for every rule $(l, r) \in R$. Let $\to_R^*$ be the reflexive and transitive closure of [one-step rewriting](step.md) with $R$. For a language $L \subseteq A^*$ let

$$\Delta_R^*(L) = \{ y \in A^* : x \to_R^* y \text{ for some } x \in L \}$$

be the set of its descendants.

If $L$ is a [regular language](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md), then $\Delta_R^*(L)$ is a regular language. Moreover, from $R$ and a nondeterministic finite automaton that accepts $L$ one can compute a nondeterministic finite automaton with $\varepsilon$-moves that accepts $\Delta_R^*(L)$.

## Expansion

Start with an automaton for $L$ and add transitions, but no states, by the following rule: if a rule $(l, r)$ belongs to $R$ and the automaton can go from a state $p$ to a state $q$ while it reads $l$, add a move from $p$ to $q$ with label $r$, which is a letter or $\varepsilon$. There are finitely many possible moves, so the process ends. The language of the final automaton is closed under rewriting, because an occurrence of $l$ in an accepted word can be replaced by the new move with label $r$. In the other direction, a new move with label $r$ in an accepting path can be replaced by a path with label $l$ in the automaton before the move was added, so by induction, from the move added last to the one added first, every accepted word is a descendant of a word in $L$. The subset construction turns the final automaton into a deterministic one for the same language. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Book, Jantzen and Wrathall for the theorem on the descendants of a regular language under a monadic system, compare the statement with it, in particular whether it needs a finite or a confluent system, and give the place.

## Depends on

- [Rewriting rules](rule.md)
- [One-step rewriting](step.md)
- [Derivations in a string rewriting system](derives.md)
- [Regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Nondeterministic automata on words](../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Nondeterministic automata with ε-moves](../../automata-and-formal-languages/regular-languages-and-finite-automata/epsilon-nfa.md)

## Proof depends on

None.

## Sources

- R. V. Book, M. Jantzen and C. Wrathall, "Monadic Thue systems", *Theoretical Computer Science* 19 (1982), 231–251 (not read; unverified).
- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993 (not read; unverified).
