# Amalgamating asynchronous accepting runs along a single shared tape

A finite multitape automaton has finitely many states and edges, with designated initial and final states. Each edge carries one finite word per tape, possibly empty on every tape. A finite path from an initial to a final state accepts the tuple obtained by concatenating its labels separately on each tape. A path of length zero gives the tuple of empty words.

Let $A$ and $B$ be two such automata on finite tape sets $I$ and $J$ with $I\cap J=\{z\}$. Each tape has a finite alphabet, the same for $z$ in both machines. Write $L(A)$ and $L(B)$ for their accepted relations.

Normalize each machine by splitting an edge with $k>0$ letters in total into a chain of $k$ steps, each carrying one letter on one tape and preserving the order on each tape. The intermediate states are private to the chain, neither initial nor final, with no other incident edges. Keep an all-empty edge as one silent step. Let $Q_A$ and $Q_B$ be the resulting state sets.

One can effectively construct an automaton $P$ on $I\cup J$ with state set $Q_A\times Q_B$ and at most one letter in total per step, such that

$$
L(P)=\{w : w|_I\in L(A),\ w|_J\in L(B)\}.
$$

Here $w|_I$ and $w|_J$ restrict the tuple to the indicated tapes. Every pair of accepting runs with the same word on $z$ can be interleaved in $P$ in their respective orders after normalization. The two occurrences at each position of the shared word are matched and recorded once. The shared word may be empty.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md): word labels and acceptance by finite paths.

## Proof depends on

None.

## Sources

The join along one shared tape is derived here. The references give context for synchronization of transducers.

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", Logical Methods in Computer Science 9(3:1), 2013, doi:[10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9(3:1)2013); arXiv:1304.4150v2, <https://arxiv.org/abs/1304.4150v2>: Lemma 6.8 with the proof of Theorem 6.7 (not read; unverified).
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>: Section 5.1.3, Proposition 14, which restates it for several tracks (not read; unverified).
