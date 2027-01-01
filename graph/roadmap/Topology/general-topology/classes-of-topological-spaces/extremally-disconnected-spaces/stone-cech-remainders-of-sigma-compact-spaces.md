# Stone–Čech remainders of σ-compact locally compact spaces

Let $X$ be a Hausdorff space in which every point has a compact neighbourhood and which is the union of countably many compact subsets. Let $\beta X$ be its Stone–Čech compactification, that is, a compact Hausdorff space that contains $X$ as a dense subspace and is such that every continuous function $X \to [0, 1]$ is the restriction of a continuous function $\beta X \to [0, 1]$.

Then the subspace $Y = \beta X \setminus X$, which is empty if $X$ is compact, is an F-space: for any two disjoint cozero-sets $U$ and $V$ of $Y$ there is a continuous function $k : Y \to [0, 1]$ with $k(y) = 0$ for all $y \in U$ and $k(y) = 1$ for all $y \in V$. Here a cozero-set of $Y$ is a set of the form $\{y \in Y : h(y) \ne 0\}$ for a continuous function $h : Y \to \mathbb{R}$.

## Expansion

As $X$ is locally compact, it is open in $\beta X$, so $Y$ is compact. Write $X$ as the union of compact sets $K_1, K_2, \dots$. By Urysohn's lemma there are continuous functions $h_n : \beta X \to [0, 1]$ that are $0$ on $Y$ and $1$ on $K_n$. The sum $h = \sum_{n \ge 1} 2^{-n} h_n$ converges uniformly, so it is a continuous function $\beta X \to [0, 1]$, and it is $0$ on $Y$ and positive on $X$. Let $U$ and $V$ be the sets where the continuous functions $u$ and $v$ on $Y$ are not $0$, and suppose that $U$ and $V$ are disjoint. The function $|v| - |u|$ is negative on $U$ and positive on $V$, and by Tietze's theorem it extends to a continuous real function $F$ on $\beta X$. Cut off the function $F/h$ on $X$ at $0$ and $1$, and extend the result to a continuous function $k$ on $\beta X$. Every point of $U$ has a neighbourhood in $\beta X$ on whose intersection with $X$ the function $F/h$ is negative, and every point of $V$ has one on whose intersection with $X$ it is greater than $1$. Since $X$ is dense, $k$ is $0$ on $U$ and $1$ on $V$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Gillman and Henriksen and in the book of Gillman and Jerison for the remainders of locally compact σ-compact spaces, compare the statement and the definition of F-spaces with them and give the places.

## Depends on

- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md): for the separation that is assumed
- [Compact space](../../../topological-spaces/compact-space.md): for the compact neighbourhoods and the compactification
- [A countable union of compact sets](../../../compactness/sigma-compact-subsets/a-countable-union-of-compact-sets.md): for σ-compact spaces
- [Dense subset of a topological space](../../../topological-spaces/open-and-closed-sets/dense-subset.md): for the compactification
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md): for the extension property and the cozero-sets
- [Basically disconnected spaces and F-spaces](basically-disconnected-spaces-and-f-spaces.md): for the definition of an F-space

## Proof depends on

- [Urysohn's lemma](../../urysohn-lemma.md): for the functions $h_n$
- [Tietze extension theorem for functions into a closed interval](../../tietze-extension.md): for the function $F$
- [A compact subset of a Hausdorff space is closed](../../hausdorff-separation/compact-in-hausdorff-closed.md): for the sets $K_n$ in $\beta X$

## Sources

- L. Gillman and M. Henriksen, *Rings of continuous functions in which every finitely generated ideal is principal*, Transactions of the American Mathematical Society 82 (1956), 366–391 (not read; unverified).
- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
