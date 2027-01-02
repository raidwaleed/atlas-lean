# An obstruction to a global isodepth: transverse coordinate rules across a shared edge

A global isodepth model represents a vector of expression values $f(x,y)$ as $h(d(x,y))$, with a single continuously differentiable scalar field $d:\mathbb R^2\to\mathbb R$. Each component of $f$ must then be recoverable from $d$ by a scalar function.

**Theorem.** Let $U,V$ be open convex subsets of the real plane whose closures have at least two distinct points in common. There is no continuously differentiable $d:\mathbb R^2\to\mathbb R$ and function $g:\mathbb R\to\mathbb R$ such that

$$
g(d(x,y))=x\quad\text{on }U,\qquad g(d(x,y))=y\quad\text{on }V.
$$

In particular, take the interiors of two adjacent closed squares of positive side length sharing an edge in a rectangular tissue slice. If one component of the expression vector equals the first coordinate in the first interior and the second coordinate in the second, a global isodepth model is impossible even with an arbitrary scalar readout for that component, hence also with a piecewise continuously differentiable one. No expression value is prescribed on the shared edge.

In the original setting a tissue slice $T\subseteq\mathbb R^2$ carries $G$ expression coordinates $f=(f_1,\ldots,f_G):T\to\mathbb R^G$. The field $d$ is a common topographic coordinate and $h:\mathbb R\to\mathbb R^G$ is piecewise continuously differentiable. At every interior point $(x,y)$ of $T$ such that $h_j$ is differentiable at $d(x,y)$, the chain rule gives $\nabla f_j(x,y)=h_j'(d(x,y))\,\nabla d(x,y)$. Domains defined by ranges of $d$ are unions of its level sets in $T$. The two square interiors can instead have separate expression rules, with values on the edge assigned to either domain. The two coordinate gradients are perpendicular, as for gradients along distinct perpendicular anatomical axes; this example motivates domain-specific isodepths.

## Remarks

These remarks are not part of the formal statement (derived here).

In a global isodepth model $f=h\circ d$ with $d$ continuously differentiable, wherever $f_j$ is differentiable in the interior of $T$ and $\nabla d\ne0$, $\nabla f_j$ is parallel to $\nabla d$ even without differentiability of $h_j$, since $f_j$ is constant along the regular level curve. At interior points with $\nabla d=0$, local Lipschitz continuity of $h_j$ at the attained value suffices for $\nabla f_j=0$.

## Proof sketch

(outline; not compared with the source's proof)

On any vertical slice of $U$, the field $d$ is constant. Otherwise a value strictly between two values on the slice would also occur on a nearby parallel slice: shift the two points a small distance horizontally, use openness and continuity, and apply the intermediate value theorem on the segment between the shifted points. Applying $g$ would give two distinct first coordinates for the same value. The same argument on $V$ gives constancy on horizontal slices.

The vertical derivative of $d$ thus vanishes on $U$ and the horizontal derivative on $V$. By continuity of the derivative both vanish on $B=\overline U\cap\overline V$. The mean value inequality on this convex set makes $d$ constant there.

Suppose two points of $B$ differ in their first coordinates. Each strictly intermediate first coordinate occurs in $B$ by convexity, and also in $U$ by approximating the two points from $U$ and using convexity again. The open segment joining points of $U$ and $B$ with that same first coordinate lies in $U$. Constancy on the vertical slice and continuity up to the endpoint in $B$ show that $g$ must recover this coordinate from the common value of $d$ on $B$, which is impossible for two different intermediate coordinates. Using $V$ gives the same conclusion for the second coordinate. Thus $B$ cannot contain two distinct points.

For axis-aligned squares there is also an argument using just continuity of $d$. Distinct vertical slices in the first interior have disjoint interval images, since $g$ recovers the first coordinate. Only countably many of these intervals can have positive length, since each such interval contains a rational. By continuity from the remaining slices, $d=\alpha(x)$ on the first interior. Likewise $d=\beta(y)$ on the second. On a vertical shared edge $x=x_0$, the limit of $\alpha(x)$ from the first square must equal $\beta(y)$ for each interior height of the edge. Thus $\beta$ is constant over the whole open height interval, making recovery of $y$ impossible. A horizontal edge interchanges the roles. Only $d$ has to agree across the edge, not the expression values.

## Sources

- U. Chitra, S. Dan, F. Krienen, B. J. Raphael, *GASTON-Mix: a unified model of spatial gradients and domains using spatial mixture-of-experts*, Bioinformatics (2025), Section 2.1 (Eqs. 1-2), Section 2.2 (Eq. 3, Theorem 1), Section 2.3 (Eqs. 4-8, domain-specific spatial topography problem), Section 2.4 (spatial mixture-of-experts, Eq. 9). <https://doi.org/10.1093/bioinformatics/btaf254> (PMC12261403)
