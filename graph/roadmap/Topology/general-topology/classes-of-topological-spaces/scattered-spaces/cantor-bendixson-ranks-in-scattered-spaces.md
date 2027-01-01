# Cantor–Bendixson ranks in scattered spaces

Let $X$ be a topological space, which may be empty; no separation axiom is assumed. A point $a$ of a subset $A \subseteq X$ is *isolated in* $A$ if there is an open set $U$ of $X$ with $U \cap A = \{a\}$. The space $X$ is *scattered* if every nonempty subset $A$ of $X$ has a point that is isolated in $A$. Define subsets $X^{(\alpha)}$ of $X$ for all ordinals $\alpha$ by

- $X^{(0)} = X$,
- $X^{(\alpha + 1)}$ is the set of the points of $X^{(\alpha)}$ that are not isolated in $X^{(\alpha)}$,
- $X^{(\lambda)} = \bigcap_{\alpha < \lambda} X^{(\alpha)}$ for limit ordinals $\lambda$.

Then $X$ is scattered if and only if $X^{(\alpha)} = \varnothing$ for some ordinal $\alpha$.

Let $X$ be scattered. Then for every point $x \in X$ there is exactly one ordinal $\operatorname{rk}(x)$, the *Cantor–Bendixson rank* of $x$, such that $x$ is in $X^{(\operatorname{rk}(x))}$ and not in $X^{(\operatorname{rk}(x) + 1)}$. Moreover, the least ordinal $\alpha$ with $X^{(\alpha)} = \varnothing$ is the least ordinal that is greater than $\operatorname{rk}(x)$ for all $x \in X$.

## Expansion

The sets $X^{(\alpha)}$ decrease as $\alpha$ grows. They cannot all be different, so $X^{(\alpha)} = X^{(\alpha + 1)}$ for some $\alpha$. This set has no isolated points, so it is empty if $X$ is scattered. Conversely, let $X^{(\alpha)} = \varnothing$, and let $A$ be a nonempty subset of $X$. The least ordinal $\beta$ for which $A$ is not contained in $X^{(\beta)}$ is not $0$ and not a limit ordinal, so $\beta = \gamma + 1$. A point of $A$ that is not in $X^{(\gamma + 1)}$ is isolated in $X^{(\gamma)}$, and so in $A$. In the same way, for a point $x$ of a scattered space the least $\beta$ with $x \notin X^{(\beta)}$ is a successor $\gamma + 1$, and $\gamma$ is the rank of $x$. So $X^{(\beta)}$ consists of the points whose rank is at least $\beta$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Semadeni for scattered spaces and their derivatives, and in the book of Kechris for Cantor–Bendixson ranks, compare the statement and the convention for the rank of a point with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Is Scattered](../../../../GroupTheory/profinite-and-topological-groups/kourovka9-problem47/is-scattered.md)
- [The perfect kernel of a set](../../../descriptive-set-theory/cantor-bendixson-derivatives-and-perfect-kernels/the-perfect-kernel-of-a-set.md), for the iterated derived sets

## Proof depends on

None.

## Sources

- Z. Semadeni, *Banach Spaces of Continuous Functions*, PWN, Warsaw, 1971 (not read; unverified).
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer-Verlag, 1995 (not read; unverified).
