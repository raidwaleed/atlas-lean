# Cauchy's perimeter formula for convex plane bodies

Let $K\subseteq\mathbb R^2$ be compact and convex with nonempty interior. Its perimeter $\operatorname{per}(K)$ is the length of a once-around traversal of its boundary: the supremum, over finite partitions of the traversal interval, of the sums of Euclidean distances between successive boundary points. Then

$$
\operatorname{per}(K)=\pi\,\mathbb E_u\,w_K(u)=\frac12\int_0^{2\pi}w_K(\cos\theta,\sin\theta)\,d\theta,
$$

where $w_K$ is the [directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md) and $\mathbb E_u$ averages over the unit vectors $u=(\cos\theta,\sin\theta)$ with $\theta$ uniform on $[0,2\pi)$. For a disc of radius $r$ every width is $2r$ and the formula gives $2\pi r$.

By this formula, perimeter is monotone under inclusion for these bodies. This fails when the smaller set is not convex: the simple star-shaped polygon with sixteen equally spaced vertex directions and alternating radii $1$ and $1/4$ lies in the unit disc, but each side has length at least $1-1/4$, so its perimeter is at least $12>2\pi$.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)
- [Directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md)

## Proof depends on

- [A compact convex plane body has rectifiable boundary](convex-boundary-rectifiable.md)
- [Length seen from a random direction](directional-variation.md)
- [A closed plane path's shadow travels at least twice its width](closed-path-shadow-covers-twice-the-width.md)

## Expansion

- Check the statement against the cited source.
- Apply the directional length identity to a once-around traversal of the boundary, so that $\operatorname{per}(K)=(\pi/2)\,\mathbb E_u L(h_u)$, and bound $L(h_u)\ge 2w_K(u)$ by the closed-path lemma. For the reverse inequality, establish the two monotone sweeps: along the boundary of a convex body the height $u\cdot x$ increases from its minimum to its maximum along one boundary arc and decreases along the other.

## Sources

- D. H. Fremlin, [*Measure Theory*, vol. 4, ch. 47](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf), §475S, pp. 83–84 (not read; unverified) (Cauchy’s perimeter theorem). In the plane the projection onto the line perpendicular to the normal has length equal to the width along that line.
