# Basically disconnected spaces and F-spaces

Let $X$ be a topological space; no separation axiom is assumed. A *cozero-set* of $X$ is a set of the form $\{x \in X : h(x) \ne 0\}$ for a continuous function $h : X \to \mathbb{R}$.

- $X$ is *extremally disconnected* if the closure of every open subset of $X$ is open.
- $X$ is *basically disconnected* if the closure of every cozero-set of $X$ is open. Cozero-sets are open, so every extremally disconnected space is basically disconnected.
- $X$ is an *F-space* if for any two disjoint cozero-sets $U$ and $V$ of $X$ there is a continuous function $k : X \to [0, 1]$ with $k(x) = 0$ for all $x \in U$ and $k(x) = 1$ for all $x \in V$.

Every basically disconnected space is an F-space.

## Expansion

Let $U$ and $V$ be disjoint cozero-sets of a basically disconnected space. The closure of $U$ is open and closed. It does not meet $V$, because $V$ is open and does not meet $U$. So the function that is $0$ on the closure of $U$ and $1$ on its complement is continuous and has the required values on $U$ and $V$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Gillman and Jerison and in the article of Gillman and Henriksen for basically disconnected spaces and F-spaces, compare the definitions, the separation that is assumed and the statement with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md): for the spaces of the statement
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md): for the cozero-sets and the separating function
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md): for the definitions

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../topological-spaces/closure-neighbourhood-characterization.md): for disjoint open sets and the closure of one of them

## Sources

- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
- L. Gillman and M. Henriksen, *Rings of continuous functions in which every finitely generated ideal is principal*, Transactions of the American Mathematical Society 82 (1956), 366–391 (not read; unverified).
