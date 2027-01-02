# Behrend's construction of sets of integers without three-term arithmetic progressions

Let $n \ge 1$ and $m \ge 1$ be integers. For an integer $k \ge 0$ let $S_k$ be the set of the points $x = (x_1, \dots, x_n)$ with coordinates in $\{0, 1, \dots, m-1\}$ and $x_1^2 + \cdots + x_n^2 = k$, and for $x \in S_k$ put

$$\varphi(x) = \sum_{i=1}^{n} x_i (2m-1)^{i-1}.$$

For every $k \ge 0$, $\varphi$ is injective on $S_k$, and $\varphi(S_k)$ is a subset of $\{0, 1, \dots, (2m-1)^n - 1\}$ without a nontrivial three-term arithmetic progression: there are no $a, b, c \in \varphi(S_k)$ with $a \ne c$ and $a + c = 2b$. For at least one $k$, the set $\varphi(S_k)$ has at least $m^{n-2}/n$ elements.

## Expansion

For $m = 1$ the set $S_k$ is empty or consists of the zero vector, and the first part is clear. Let $m \ge 2$. The coordinates of $x$ are digits in base $2m-1$, so $\varphi$ is injective on $S_k$ and its values are less than $(2m-1)^n$. If $\varphi(x) + \varphi(z) = 2\varphi(y)$ with $x, y, z \in S_k$, both sides are written in base $2m-1$ with the digits $x_i + z_i$ and $2y_i$, which are at most $2m-2$. So the digits agree and $x + z = 2y$. As $x$, $y$ and $z$ lie on one sphere with centre $0$, the identity $|x - z|^2 = 2|x|^2 + 2|z|^2 - |x+z|^2 = 0$ gives $x = z$. For the number of elements, take a $k$ as in [Behrend's lemma](behrend-large-sphere.md) for the coordinates $0, \dots, m-1$; the lemma gives at least $m^n/(n m^2)$ points in $S_k$, and $\varphi$ is injective there. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Zhao's book for Behrend's construction, compare the statement with it, the range of the coordinates and the base included, and give the place.

## Depends on

None.

## Proof depends on

- [Behrend's lemma: some sphere contains many lattice points of a cube](behrend-large-sphere.md)

## Sources

- Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*, Cambridge University Press, 2023 (not read; unverified).
- F. A. Behrend, "On sets of integers which contain no three terms in arithmetical progression", *Proceedings of the National Academy of Sciences of the USA* 32 (1946), 331–332, [doi:10.1073/pnas.32.12.331](https://doi.org/10.1073/pnas.32.12.331) (not read; unverified).
