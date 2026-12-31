# Complex lines in a hypersurface with indefinite Levi form

Consider the real hypersurface in $\mathbb C^3$ given by

$$M=\{(z_1,z_2,w):\operatorname{Im}w=|z_1|^2-|z_2|^2\}.$$

Put $r=|z_1|^2-|z_2|^2-\operatorname{Im}w$, so that $M=\{r=0\}$. At each point of $M$, $r$ is a smooth [local defining function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md) for the side $r<0$, with nonzero differential. Write $z_3=w$. At $p\in M$ the complex tangent space consists of the vectors $v\in\mathbb C^3$ with $r_{z_1}(p)v_1+r_{z_2}(p)v_2+r_{z_3}(p)v_3=0$, where $r_{z_j}=\partial r/\partial z_j$, and the Levi form of $r$ is the form

$$(u,v)\mapsto\sum_{j,k=1}^3 r_{j\bar k}(p)\,v_j\,\overline{u_k}$$

on this space, where $r_{j\bar k}$ are the entries of the [complex Hessian](complex-hessian.md). At every point of $M$ this form is Hermitian and nondegenerate on the complex tangent space, and it is indefinite: its values at pairs $(v,v)$ include a positive and a negative number.

For every real $\theta$, the complex line $L_\theta=\{(e^{i\theta}s,s,0):s\in\mathbb C\}$ lies in $M$. Yet if a complex analytic subvariety of $\mathbb C^3$ contains all the $L_\theta$, it contains the whole plane $w=0$. Since that plane is not contained in $M$, no complex analytic subvariety contained in $M$ contains all these lines. Here a complex analytic subvariety of $\mathbb C^3$ is an [analytic set](../../../../AlgebraicGeometry/hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/is-analytic-set.md): near each point of $\mathbb C^3$ it is the common zero set of finitely many holomorphic functions.

## Proof sketch

For the plane, let $X$ be a complex analytic subvariety that contains all the lines. On each slice $z_2=s\ne0$, $w=0$, the set $X$ contains the circle $|z_1|=|s|$, and the identity theorem propagates the vanishing of the local defining functions from this circle to the whole slice. The set $X$ is closed, which supplies the remaining slice $z_2=0$ in the plane.

The proof uses [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md) and [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.2, printed p. 197, and Figure 6.10, p. 198. Lebl states the containment of the entire plane without giving the slice proof. For the ambient analytic-set definition see [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182); for the Levi form restricted to complex tangent vectors see [Definition 2.3.5, p. 66](https://www.jirka.org/scv/scv.pdf#page=66).
- Pinned Mathlib gives the [one-variable identity theorem for accumulating zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L206-L214).
