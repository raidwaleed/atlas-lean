# The Arens space of iterated convergent sequences

Let $S$ be the countable set that consists of the pairwise different points $a$, $b_n$ for $n \in \mathbb{N}$, and $c_{n,k}$ for $n, k \in \mathbb{N}$. Call a subset $U \subseteq S$ open if

- for every $n$ with $b_n \in U$, the set $U$ contains $c_{n,k}$ for all but finitely many $k$, and
- if $a \in U$, the set $U$ contains $b_n$ for all but finitely many $n$.

This is a topology on $S$. With this topology $S$ has the following properties.

1. $S$ is a Hausdorff space.
2. $S$ is sequential: a subset $U \subseteq S$ is open whenever every sequence in $S$ that converges to a point of $U$ has all but finitely many of its terms in $U$.
3. The point $a$ lies in the closure of $C = \{c_{n,k} : n, k \in \mathbb{N}\}$, but no sequence of points of $C$ converges to $a$. So $S$ is not a Fréchet–Urysohn space.

## Expansion

For each $n$ the sequence $c_{n,0}, c_{n,1}, \dots$ converges to $b_n$, and the sequence $b_0, b_1, \dots$ converges to $a$. These sequences alone force a set as in the second property to be open. Every open set that contains $a$ contains some $b_n$, and so some $c_{n,k}$; hence $a$ is in the closure of $C$. Suppose that a sequence of points of $C$ converges to $a$. For each $n$ the complement of $\{b_n\} \cup \{c_{n,k} : k \in \mathbb{N}\}$ is an open set that contains $a$, so the sequence has only finitely many terms of the form $c_{n,k}$ with this $n$. Then the complement of the set of all terms of the sequence is an open set that contains $a$ and no term, which is a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Arens for the example of a space in which a point of a closure is not the limit of a sequence, and in the first article of Franklin for the space with this topology, compare the statement with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Detecting closure by sequences in a Fréchet–Urysohn space](../../../../Analysis/operator-theory/sequences-detect-closure.md), for Fréchet–Urysohn spaces

## Proof depends on

None.

## Sources

- R. Arens, *Note on convergence in topology*, Mathematics Magazine 23 (1950), 229–234 (not read; unverified).
- S. P. Franklin, *Spaces in which sequences suffice*, Fundamenta Mathematicae 57 (1965), 107–115 (not read; unverified).
