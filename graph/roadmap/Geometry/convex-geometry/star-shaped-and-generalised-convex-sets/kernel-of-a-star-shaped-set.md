# The kernel of a star-shaped set

Let $E$ be a real vector space, and for $x, y \in E$ let $[x, y] = \{(1 - t) x + t y : 0 \le t \le 1\}$ be the segment from $x$ to $y$. Let $S$ be a subset of $E$. The *kernel* of $S$ is the set

$$
\ker S = \{x \in S : [x, y] \subseteq S \text{ for all } y \in S\},
$$

and $S$ is *star-shaped* if $\ker S$ is not empty.

Then $\ker S$ is convex for every subset $S$ of $E$, star-shaped or not; the empty set is convex.

## Expansion

Let $x_1$ and $x_2$ be in the kernel, let $z \in [x_1, x_2]$ and $y \in S$, and let $w \in [z, y]$. Then $w$ is a convex combination of $x_1$, $x_2$ and $y$. So $w = x_1$, or $w \in [x_1, u]$ for some point $u \in [x_2, y]$. In the second case $u \in S$, because $x_2$ is in the kernel, and then $w \in S$, because $x_1$ is in the kernel. So $[z, y] \subseteq S$ for every $y \in S$, and with $w = z$ this gives $z \in S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Brunn and in the book of Valentine for the kernel of a star-shaped set, compare the statement and the definitions with them and give the places.

## Depends on

- [Convexity along rays from one centre](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/star-convex-sets/convexity-along-rays-from-one-centre.md)

## Proof depends on

None.

## Sources

- H. Brunn, *Über Kerneigebiete*, Mathematische Annalen 73 (1913), 436–440 (not read; unverified).
- F. A. Valentine, *Convex Sets*, McGraw-Hill, 1964 (not read; unverified).
