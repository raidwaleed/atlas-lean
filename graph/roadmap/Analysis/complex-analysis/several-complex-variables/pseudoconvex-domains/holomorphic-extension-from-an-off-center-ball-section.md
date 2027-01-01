# Holomorphic extension from an off-center ball section

Let $U=\{(z,w)\in\mathbb C^2:|z|^2+|w-1|^2<4\}$ and $L=\{w=0\}$. The section $U\cap L$ identifies with the disc $D=\{|z|<\sqrt{3}\}$. Suppose $f:D\to\mathbb C$ is holomorphic and admits no holomorphic continuation through any point of $\partial D$.

There exists a holomorphic $F:U\to\mathbb C$ such that $F(z,0)=f(z)$ for every $z\in D$.

## Proof sketch

One proof uses:

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): compose the slice function with a holomorphic retraction; the real chain rule preserves complex-linearity of the derivative, which gives complex differentiability.

## Remarks

The source's claims beyond the statement above. Lebl, Example 4.5.2, p. 146, observes that evaluating the slice function at the first coordinate fails outside its disc of definition.

The statement uses:

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): $U$ is the Euclidean open ball of radius $2$ centered at $(0,1)$, not the unit ball centered at the origin.
- [Linear map](../../../../Algebra/modules/linear-map.md): the line $L$ is the kernel of $(z,w)\mapsto w$; the section is $U\cap L$, not the whole kernel. The competing projection is $(z,w)\mapsto z$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the indicated open set; on the section it is tested in the coordinate $z$.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the noncontinuation hypothesis concerns the circle $\partial D$ in the one-variable plane.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=146), v4.5 (December 9, 2026), §4.5, Example 4.5.2 and Figure 4.6, printed p. 146. The example states the slice radius, the failure of extension by first-coordinate projection, and the existence of an extension.
