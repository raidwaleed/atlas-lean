# P-spaces and von Neumann regular rings of continuous functions

A topological space $X$ is a *P-space* if every $G_\delta$ set of $X$, that is, every intersection of countably many open sets, is open. It is *completely regular* if for every open set $U \subseteq X$ and every point $x \in U$ there is a continuous function $h : X \to [0, 1]$ with $h(x) = 0$ and $h(y) = 1$ for all $y \in X \setminus U$; points need not be closed. Let $C(X)$ be the commutative ring of all continuous functions $X \to \mathbb{R}$ with pointwise operations. It is *von Neumann regular* if for every $f \in C(X)$ there is $g \in C(X)$ with $f = f^2 g$.

Let $X$ be a completely regular space. Then $X$ is a P-space if and only if the ring $C(X)$ is von Neumann regular.

## Expansion

In a P-space the zero set of a continuous real function $f$ is the intersection of the open sets where $|f| < 1/n$, so it is open and closed. The function that is $1/f$ outside the zero set and $0$ on it is then continuous, and it is a $g$ as required. Conversely, if $f = f^2 g$, then $fg$ is a continuous function with values in $\{0, 1\}$ and the same zero set as $f$, so this zero set is open. Now let $x$ lie in the intersection $G$ of open sets $U_1, U_2, \dots$. Complete regularity gives functions $h_n$ that vanish at $x$ and are $1$ outside $U_n$. Since $0 \le h_n \le 1$, the series $\sum_n 2^{-n} h_n$ converges uniformly to a continuous function. Its zero set is an open set that contains $x$ and is contained in $G$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Gillman and Henriksen and in the book of Gillman and Jerison for the characterisations of P-spaces by the ring of continuous functions, compare the statement and the separation that is assumed with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [A countable intersection of open sets is a $G_\delta$](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/countable-open-intersection.md), for $G_\delta$ sets
- [Zero-ideal cleanness characterizes von Neumann regular rings](../../../../RingTheory/commutative-rings/clean-commutative-rings/zero-clean-von-neumann-regular.md), for von Neumann regular rings

## Proof depends on

None.

## Sources

- L. Gillman and M. Henriksen, *Concerning rings of continuous functions*, Transactions of the American Mathematical Society 77 (1954), 340–362 (not read; unverified).
- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
