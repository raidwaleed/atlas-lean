# Product structure of volume near a point of an Anosov flow

Let $\varphi_t$ be a smooth Anosov flow on a closed connected smooth Riemannian manifold $M$, with the [strong and weak leaves](strong-and-weak-foliations-of-an-anosov-flow.md) $W^s,W^u,W^{ws},W^{wu}$, and let $x_0\in M$. For $\rho>0$ let $W^j_\rho(x)$ be the open ball of radius $\rho$ about $x$ in the leaf $W^j(x)$.

For every $\rho>0$ there are $0<\varepsilon<\rho$, connected open neighborhoods $A$ of $x_0$ in $W^u_\rho(x_0)$ and $B$ of $x_0$ in $W^s_\rho(x_0)$, a homeomorphism $\Psi$ from $(-\varepsilon,\varepsilon)\times A\times B$ onto an open neighborhood of $x_0$ in $M$, and continuous maps $\theta:A\times B\to(-\varepsilon/4,\varepsilon/4)$ and $v:A\times B\to M$ such that, for all $|t|<\varepsilon$, $u\in A$ and $q\in B$:

1. $\Psi(t,u,q)=\varphi_t(\Psi(0,u,q))$, $\Psi(0,u,x_0)=u$ and $\Psi(0,x_0,q)=q$;
2. $\Psi(0,u,q)\in W^s_\rho(u)$ and $\Psi(0,u,q)=\varphi_{\theta(u,q)}(v(u,q))$ with $v(u,q)\in W^u_\rho(q)$, and $\theta(u,x_0)=\theta(x_0,q)=0$;
3. a Borel subset $N$ of the image of $\Psi$ has Riemannian volume zero if and only if $\Psi^{-1}(N)$ is a null set for the product of Lebesgue measure on $(-\varepsilon,\varepsilon)$ and the induced Riemannian volumes of the leaves on $A$ and $B$.

For small $\rho$ the point $\Psi(0,u,q)$ is the only one in $W^s_\rho(u)$ that lies on an orbit segment of length at most $2\rho$ about a point of $W^u_\rho(q)$, so $\theta$ and $v$ do not depend on the choices on smaller neighborhoods. The function $\theta$ is the *temporal displacement*: the point $\Psi(t,u,q)$ lies in $W^s(\varphi_t(u))$ and in $W^u(\varphi_{t+\theta(u,q)}(q))$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Strong and weak foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Null sets under both strong holonomies](null-sets-under-both-strong-holonomies.md)

## Expansion

Items 1 and 2 follow from the transversality of the local leaves and the invariance of the leaves under the flow. For item 3 take a smooth foliation whose leaves are transversal to the weak unstable leaves, use Fubini's theorem for it, and move null sets along the weak unstable leaves to $B$; this needs the absolute continuity of the holonomy along weak unstable leaves between smooth transversals, not only between stable leaves. Then use the holonomy along strong stable leaves.

## Sources

- D. V. Anosov and Ya. G. Sinai, *Some smooth ergodic systems*, Russian Math. Surveys 22 (1967), no. 5, 103–167, [DOI: 10.1070/RM1967v022n05ABEH001228](https://doi.org/10.1070/RM1967v022n05ABEH001228) (not read; unverified), for the absolute continuity of the foliations.
- M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press, 2002, Chapter 6 (not read; unverified), for the case of diffeomorphisms.

The statement in this form is written out here.
