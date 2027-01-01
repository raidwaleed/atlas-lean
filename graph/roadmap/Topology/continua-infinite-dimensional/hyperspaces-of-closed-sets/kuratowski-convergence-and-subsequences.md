# Kuratowski convergence and subsequences of closed sets

Let $X$ be a topological space, and let $(F_n)_{n \in \mathbb{N}}$ be a sequence of closed subsets of $X$, each of which may be empty. The *lower limit* of the sequence is the set of all points $x \in X$ such that every open set that contains $x$ meets $F_n$ for all but finitely many $n$. The *upper limit* is the set of all points $x \in X$ such that every open set that contains $x$ meets $F_n$ for infinitely many $n$. The sequence *converges in the sense of Kuratowski* to a set $F \subseteq X$ if its lower limit and its upper limit are both equal to $F$.

Let $X$ be second countable; no separation axiom is assumed. Then every sequence of closed subsets of $X$ has a subsequence that converges in the sense of Kuratowski to a closed subset of $X$, which may be empty.

## Expansion

Take a countable base, add the empty set and allow repetitions, so that it can be listed as $B_1, B_2, \dots$. Pass step by step to subsequences: in step $m$, if infinitely many members of the present subsequence do not meet $B_m$, keep only these members, and otherwise change nothing. Take a diagonal sequence. Then for every $m$ either almost all members of the diagonal sequence meet $B_m$, or almost all do not meet it. If $x$ is not in its lower limit, some $B_m$ that contains $x$ is not met by infinitely many of its members. So almost all do not meet $B_m$, and $x$ is not in the upper limit. Hence the two limits agree. They are closed, because an open set that contains a point of the closure of the upper limit contains a point of the upper limit. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Kuratowski and Beer for lower and upper limits of sequences of sets and for the choice of a convergent subsequence, compare the statement and the conditions on the space with them and give the places.

## Depends on

- [Closed set](../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Second-countable topological space](../../topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../topological-spaces/closure-neighbourhood-characterization.md)

## Sources

- K. Kuratowski, *Topology*, Volume I, Academic Press and PWN, 1966 (not read; unverified).
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Kluwer Academic Publishers, 1993 (not read; unverified).
