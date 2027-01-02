# Uniformization of rational relations by rational functions

Let $A$ and $B$ be finite alphabets and let $R \subseteq A^* \times B^*$ be a [rational relation](../part-01/rational-relations-and-transducers.md). Its *domain* is the set of all $x \in A^*$ for which there is a word $y \in B^*$ with $(x, y) \in R$.

Then there is a partial function $f$ from $A^*$ to $B^*$ such that

1. $f(x)$ is defined exactly for the words $x$ in the domain of $R$,
2. $(x, f(x)) \in R$ for every $x$ in the domain of $R$, and
3. the graph $\{(x, f(x)) : x \text{ in the domain of } R\}$ is a rational relation, that is, $f$ is a rational function.

## Expansion

Take a transducer for $R$ whose transitions read at most one letter. For two states $p, q$ and a letter $a$ such that some path from $p$ to $q$ has input $a$ and ends with the transition that reads $a$, choose the output of one such path, and for each state from which a final state can be reached with empty input choose the output of one such path. With these choices each word $x = a_1 \cdots a_n$ in the domain of $R$ is read along at least one sequence $q_0, q_1, \dots, q_n$ of states, and each such sequence has one output $y$, with $(x, y) \in R$. Order the states and let $f(x)$ be the output of the lexicographically least sequence for $x$. To recognise this sequence a transducer stores, besides the present state, the set of all states that are reached on the same input by a lexicographically smaller sequence. There are finitely many such sets, so $f$ is a rational function. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Eilenberg's book for the cross-section or uniformization theorem for rational relations, compare the statement with it, and give the place.

## Depends on

- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Proof depends on

- [Transducers realize exactly the rational transductions](../part-01/transducers-realize-exactly-the-rational-transductions.md)

## Related topics

- [Approximate sequential uniformization of rational relations is undecidable](approximate-sequential-uniformization.md)

## Sources

- S. Eilenberg, *Automata, Languages, and Machines*, Volume A, Academic Press, 1974 (not read; unverified).
- J. Sakarovitch, *Elements of Automata Theory*, Cambridge University Press, 2009 (not read; unverified).
