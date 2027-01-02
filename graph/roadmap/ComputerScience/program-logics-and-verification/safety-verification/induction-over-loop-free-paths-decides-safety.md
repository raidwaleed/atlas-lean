# Induction over loop-free paths decides safety in finite systems

Let $T$ be a transition relation on a finite set of states in which every state has a successor, with initial states $I$ and property $P$. For $i = 0, 1, 2, \dots$ check in turn:

1. if no [loop-free path](loop-free-paths-of-a-transition-system.md) of length $i$ starts in $I$, or no loop-free path of length $i$ ends outside $P$, stop with the answer that the system is $P$-safe;
2. if some path of length $i$ from a state in $I$ ends outside $P$, stop and return it as a counterexample.

This procedure terminates and is correct: it stops at some $i$ that is at most the number of states, it answers safe exactly when the system is [$P$-safe](is-psafe.md), that is, when every state reachable from $I$ satisfies $P$, and otherwise it returns a shortest counterexample path. A loop-free path visits at most as many states as there are.

From every state there are paths of every length. If the loop-free paths in step 1 are replaced by arbitrary paths, completeness is lost: there is a finite system in which every state has a successor, with sets $I$ and $P$, that is $P$-safe and has, for every $i$, a path of length $i$ that starts in $I$ and a path of length $i$ that ends outside $P$.

## Proof sketch

*Termination.* The states of a loop-free path of length $i$ are $i + 1$ different states, so there is no such path when $i$ is the number of states, so step 1 stops at that length if it is reached.

*Correctness.* If there is a counterexample path of length $n$, then the procedure stops at some $i \le n$: at $n$, step 2 stops if step 1 does not. So a returned path is a shortest one. Now let $n$ be the length of a shortest counterexample path. That path is loop-free, and for every $i \le n$ its prefix and suffix of length $i$ witness the failure of both alternatives in step 1. If the system is $P$-safe, then step 2 never stops.

*Loops.* Take two states, each with itself as only successor, one of them initial, and let $P$ hold only at the initial state.

## Sources

- M. Sheeran, S. Singh and G. Stålmarck, "Checking safety properties using induction and a SAT-solver", *Formal Methods in Computer-Aided Design (FMCAD 2000)*, LNCS 1954, Springer, 2000, pp. 108–125, Section 3, Algorithm 1 and the soundness and completeness argument after it (not read; unverified).
