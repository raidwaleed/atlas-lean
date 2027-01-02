# Minimally adequate teacher for a regular language

Fix a known finite alphabet $\Sigma$. The target is an unknown [regular language](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
$U\subseteq\Sigma^*$, where $\Sigma^*$ denotes the finite words over $\Sigma$.
A *minimally adequate teacher* for $U$ consists of two functions, one for each kind of query:
each query has one fixed answer.

- For a **membership query** on a word $w\in\Sigma^*$, the answer is yes if $w\in U$ and no otherwise.
- For an **equivalence query** on a regular language $V$ over $\Sigma$, the answer is
  yes if $V=U$. Otherwise it is a word belonging to exactly one of $U$ and $V$.
  Any such word is allowed; it is a *counterexample*.

## Remarks

One can also impose the reply rule separately on each call, without requiring the same counterexample on repeated queries. For example, over $\{a\}$ with $U=\varnothing$, a teacher may answer successive proposals of $V=\{a,aa\}$ alternately with $a$ and $aa$. Both words distinguish the languages. The two functions above describe the special case in which replies are fixed. This is not part of the formal statement.

An equivalence query can be presented by a
[deterministic automaton](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md) $M$ over $\Sigma$ with finitely many states;
then $V$ is its [accepted language](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md) $L(M)$. This is not part of the formal statement.

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §§1.1–1.2, pp. 88–89, and the opening of §2, pp. 89–90. <https://doi.org/10.1016/0890-5401(87)90052-6>
