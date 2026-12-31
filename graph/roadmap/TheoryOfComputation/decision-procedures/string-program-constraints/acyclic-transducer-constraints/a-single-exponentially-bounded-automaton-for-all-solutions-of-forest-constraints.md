# A single exponentially bounded automaton for all solutions of forest constraints

Let $\varphi$ be a finite conjunction on a finite set of variables ranging over words in a finite alphabet $\Sigma$. Its atoms are regular-membership tests $P(x)$ given by nondeterministic finite automata and rational relations $R(x,y)$ given by finite transducers. The input of length $L$ lists the alphabet, variables, atoms and machines explicitly, with all transition labels written letter by letter.

Form the undirected multigraph on the variables with one edge $\{x,y\}$ for each occurrence of a transducer atom $R(x,y)$. Assume it is a forest. In particular, loops and parallel edges are excluded, even when the two atoms list the variables in opposite orders. Unary tests add no edges.

There are a polynomial $p$ and an algorithm that, in time at most $2^{p(L)}$, constructs a nondeterministic finite automaton with one tape per variable, at most $2^{p(L)}$ states and at most $p(L)$ bits per state description. Each transition carries at most one letter in total, and silent transitions are allowed.

A tuple is a satisfying assignment of $\varphi$ if and only if it is the tuple of words read along a finite path from an initial to a final state, concatenating labels separately on each tape. An unconstrained variable may take any word. With no variables and no atoms the accepted relation consists of the empty tuple.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

- [Amalgamating asynchronous accepting runs along a single shared tape](amalgamating-asynchronous-accepting-runs-along-a-single-shared-tape.md)

## Sources

The construction and bounds are derived here. The references give context for acyclic constraints and synchronization of transducers.

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", Logical Methods in Computer Science 9(3:1), 2013, doi:[10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9(3:1)2013); arXiv:1304.4150v2, <https://arxiv.org/abs/1304.4150v2>: Lemma 6.8 with the proof of Theorem 6.7 (not read; unverified).
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>: Section 5.1.3, Proposition 14, which restates it for several tracks (not read; unverified).
