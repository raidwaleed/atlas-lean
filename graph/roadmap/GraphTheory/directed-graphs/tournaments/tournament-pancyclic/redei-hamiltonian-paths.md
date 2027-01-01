# Rédei's theorem on Hamiltonian paths of tournaments

Let $T$ be a [tournament](../tournaments-and-score-sequences/is-tournament.md) on a finite set $V$ with $n \ge 1$ elements: for any two different $u, v \in V$ exactly one of the arcs $u \to v$ and $v \to u$ belongs to $T$, and $T$ has no loops. A *Hamiltonian path* of $T$ is an ordering $v_1, \dots, v_n$ of all elements of $V$ such that $v_i \to v_{i+1}$ for every $i$ with $1 \le i < n$.

Then the number of Hamiltonian paths of $T$ is odd.

## Expansion

For a digraph $D$ on $V$ without loops let $h(D)$ be the number of its Hamiltonian paths, and let the complement of $D$ have the arcs $u \to v$ with $u \ne v$ that $D$ does not have. By inclusion and exclusion the number for the complement is the sum, over all sets $F$ of arcs of $D$, of $(-1)^{|F|}$ times the number of orderings of $V$ in which the two ends of each arc of $F$ are consecutive and in the order of the arc. This number of orderings is $0$ unless $F$ divides $V$ into disjoint directed paths, where single vertices count as paths, and it is $c!$ if there are $c$ such paths. Since $c!$ is even for $c \ge 2$, only the sets $F$ with $c = 1$ matter modulo $2$. These are the sets of arcs of the Hamiltonian paths of $D$, and so $h$ has the same parity for $D$ and for its complement.

Now let $x \to y$ be an arc of $T$. Let $D_1$ be $T$ without this arc, and let $D_2$ be $T$ with the additional arc $y \to x$. The complement of $D_2$ is $D_1$ with all arcs reversed, so $h(D_2)$ and $h(D_1)$ have the same parity. A Hamiltonian path of $D_2$ uses at most one of the arcs $x \to y$ and $y \to x$, so the numbers of those that use the first and of those that use the second have the same parity. Therefore the reversal of one arc of $T$ does not change the parity of the number of Hamiltonian paths. By such reversals one reaches the tournament of a linear order, which has exactly one Hamiltonian path. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Rédei for the theorem on the number of paths through all vertices of a tournament, compare the statement with it and give the place.

## Depends on

- [Tournament](../tournaments-and-score-sequences/is-tournament.md)
- [Directed paths](../../connectivity-of-directed-graphs/is-directed-path.md)

## Proof depends on

None.

## Related topics

- [Camion's Hamilton cycle theorem](camion-hamilton-cycle.md)

## Sources

- L. Rédei, "Ein kombinatorischer Satz", *Acta Litterarum ac Scientiarum, Szeged* 7 (1934), 39–43 (not read; unverified).
- J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston, 1968 (not read; unverified).
