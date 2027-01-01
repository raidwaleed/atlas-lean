# Alternating automata recognize exactly the regular languages

Let $\Sigma$ be a finite nonempty alphabet, as in
[Alternating automata on finite words](alternating-automata-on-finite-words.md).
All automata below read finite words over $\Sigma$.

1. For every nondeterministic finite automaton (NFA) with finite state set $Q$, possibly empty,
   there is an [alternating automaton](alternating-automata-on-finite-words.md) with the same
   language and state set $Q \sqcup \{\bot\}$, that is, $Q$ with one extra state $\bot$.
2. For every alternating automaton with finite state set $S$, there is an NFA with the same
   language and state set $2^S$, the set of all subsets of $S$.
3. For every language $L$ of finite words over $\Sigma$, $L$ is regular (recognized by a
   deterministic finite automaton) if and only if some alternating automaton with finitely
   many states recognizes exactly $L$.

## Proof sketch

The two translations (Brzozowski and Leiss; Chandra, Kozen and Stockmeyer) use disjunctions
in one direction and sets of states in the other.

Take $\bot$ as the initial state of the alternating automaton. It represents the set of
initial states of the NFA and is final exactly when some initial state of the NFA is final.
This accounts for the empty word. Keep the original final states in $Q$. On each letter,
take the disjunction of the possible successors, using all initial states at $\bot$ and
just the current state elsewhere. An empty disjunction is false.

In the other direction, the idea is to store a whole level of a run tree as the set of its
labels (see [Runs of alternating automata on finite words](finite-word-runs.md)). Start with
the singleton containing the initial state. On a letter, a set $T$ can move to any set $U$
that satisfies the transition formula of every state in $T$ on that letter. A set is final
exactly when all its members are final.

By induction on the word, the NFA accepts from $T$ exactly when every state in $T$ accepts
that word. The empty word gives the finality test. For the induction step, let $B$ be the
set of states accepting the suffix after the first letter. A successful first move leads to
some $U \subseteq B$. Since the formulas are positive, $B$ also satisfies them. Conversely,
if $B$ satisfies them, choose $U=B$. At the initial singleton this gives the same language
by [Accepted language membership](mem-language-iff.md).

For the equivalence, view a deterministic finite automaton as an NFA in one direction and
determinize the NFA on subsets of $S$ in the other.

## Sources

- M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Logics for Concurrency: Structure versus Automata*, Lecture Notes in Computer Science 1043, Springer, 1996, pp. 238–266; numbering from the author's posted version, <https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf>: Propositions 15 and 16 with their proofs.
