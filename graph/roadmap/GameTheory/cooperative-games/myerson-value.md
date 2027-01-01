# The Myerson value of a game with a communication graph

Let $v$ be a cooperative game with transferable utility on a finite set $N$ of players, with $v(\emptyset) = 0$. A communication graph is a set $g$ of two-element subsets of $N$, its links. For $S \subseteq N$ let $S/g$ be the set of connected components of the graph with vertex set $S$ whose edges are the links of $g$ contained in $S$; here $\emptyset/g = \emptyset$. The *restricted game* $v^g$ is given by

$$v^g(S) = \sum_{C \in S/g} v(C), \qquad S \subseteq N.$$

An *allocation rule* for $v$ is a map $Y$ that assigns to every communication graph $g$ on $N$ a vector $Y(g) \in \mathbb{R}^N$. It is *component efficient* if $\sum_{i \in C} Y_i(g) = v(C)$ for every $g$ and every $C \in N/g$. It is *fair* if for every $g$ and every link $\{i, j\} \in g$

$$Y_i(g) - Y_i(g \setminus \{\{i, j\}\}) = Y_j(g) - Y_j(g \setminus \{\{i, j\}\}).$$

There is exactly one allocation rule for $v$ that is component efficient and fair, and it assigns to each $g$ the Shapley value of $v^g$.

## Expansion

Uniqueness: suppose that two such rules differ, and let $g$ be a graph with the fewest links at which they do. Then $g$ has a link, because without links each component has one player. By fairness and the choice of $g$, the difference of the two rules at $g$ has the same value at the two ends of each link, so it is constant on each component; by component efficiency its sum over a component is $0$, so it vanishes. Existence: for a component $C$ of $N/g$ let $u^C(S) = v^g(S \cap C)$. Then $v^g$ is the sum of the games $u^C$, players outside $C$ are null players of $u^C$, and $u^C(N) = v(C)$; this gives component efficiency. For a link $\{i, j\}$ of $g$ the game $v^g - v^{g \setminus \{\{i, j\}\}}$ vanishes on every coalition that does not contain both $i$ and $j$. So $i$ and $j$ are interchangeable in it and have equal Shapley values, and linearity gives fairness. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Myerson's article for the existence and uniqueness of the fair allocation rule, compare the statement with it and give the place.

## Depends on

- [Cooperative game with transferable utility](shapley-value/coop-game.md), for the games
- [Shapley's formula](shapley-value/shapley-formula.md), for the Shapley value and its linearity

## Proof depends on

- [Shapley's formula is efficient](shapley-value/shapley-formula-is-efficient.md), for the total payoff in the games $u^C$
- [Shapley's formula gives nothing to null players](shapley-value/shapley-formula-satisfies-null-player-ax.md), for the players outside $C$
- [Symmetry axiom for Shapley's formula](shapley-value/shapley-formula-eq-of-are-interchangeabl.md), for the two ends of a link

## Sources

- R. B. Myerson, *Graphs and cooperation in games*, Mathematics of Operations Research 2 (1977), 225–229 (not read; unverified).
