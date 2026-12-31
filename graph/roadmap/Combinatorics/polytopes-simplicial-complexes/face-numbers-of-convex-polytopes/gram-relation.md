# Gram's relation for the angles of a convex polytope

Let $d \ge 1$ and let $P \subset \mathbb{R}^d$ be a convex polytope of [dimension](../faces-of-convex-polytopes/dim.md) $d$. For a nonempty [face](../faces-of-convex-polytopes/faces.md) $F$ of $P$ let $x$ be a point of the relative interior of $F$. The angle $\alpha(F)$ of $P$ at $F$ is the fraction

$$\alpha(F) = \frac{\operatorname{vol}(P \cap B(x, \varepsilon))}{\operatorname{vol}(B(x, \varepsilon))}$$

of the ball $B(x, \varepsilon)$ with centre $x$ and radius $\varepsilon$ that lies in $P$. For all sufficiently small $\varepsilon > 0$ it does not depend on $\varepsilon$, and it does not depend on the choice of $x$. For $0 \le i \le d - 1$ let $\alpha_i(P)$ be the sum of $\alpha(F)$ over all nonempty faces $F$ of dimension $i$. Then

$$\sum_{i=0}^{d-1} (-1)^i \alpha_i(P) = (-1)^{d-1}.$$

## Expansion

Let $C(F)$ be the cone of the directions that lead from a point $x$ of the relative interior of $F$ into $P$, and let $u$ be a unit vector that is not parallel to any facet of $P$. For a proper nonempty face $F$ at most one of $u$ and $-u$ lies in $C(F)$. One of them does exactly if the projection along $u$ maps the relative interior of $F$ into the relative interior of the projected polytope $\pi(P)$. The proper nonempty faces $F$ for which this fails correspond, with the same dimensions, to the proper nonempty faces of $\pi(P)$. So the sum of $(-1)^{\dim F}$ over the proper nonempty faces with $u$ or $-u$ in $C(F)$ is the difference of the alternating sums of the face numbers in dimensions $d$ and $d - 1$, without the polytopes themselves. By Euler's relation it is $2 (-1)^{d-1}$. The mean over all $u$ gives twice the sum in the statement, since $\alpha(F)$ is the fraction of the unit vectors that lie in $C(F)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grünbaum's book and in Shephard's article for Gram's theorem on the angle sums of a polytope, compare the statement with it and give the places.

## Depends on

- [Faces of a convex polytope](../faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../faces-of-convex-polytopes/dim.md)

## Proof depends on

- [Euler–Poincaré relation](euler-poincare.md)

## Sources

- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics 221, Springer, 2003 (not read; unverified).
- G. C. Shephard, An elementary proof of Gram's theorem for convex polytopes, *Canadian Journal of Mathematics* 19 (1967), 1214–1217 (not read; unverified).
