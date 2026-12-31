# Local strong stable plaques of an Anosov flow

Let $\varphi_t$ be a smooth [Anosov flow](anosov-flow-and-hyperbolic-splitting.md) on a closed Riemannian manifold $M$ with distance $d$, with the splitting $TM=E_0\oplus E_s\oplus E_u$ and the constants $C$ and $\theta$. Let $0<\lambda<\theta$. There are constants $\varepsilon,\eta,c>0$ and, for every $x\in M$, a map

$$
h_x:\{a\in E_s(x):|a|<\varepsilon\}\longrightarrow E_0(x)\oplus E_u(x)
$$

such that the *local strong stable plaque* $P(x)=\{p_x(a):|a|<\varepsilon\}$, $p_x(a)=\exp_x(a+h_x(a))$, has the following properties.

1. The map $h_x$ is smooth, with $h_x(0)=0$ and $Dh_x(0)=0$. So $P(x)$ is an embedded disc through $x$ with $T_xP(x)=E_s(x)$.
2. The point $h_x(a)$ and all derivatives of $h_x$ at $a$ are continuous in $(x,a)$.
3. If $y=p_x(a)$ with $|a|<\varepsilon$, then $d(\varphi_tx,\varphi_ty)\le c\,e^{-\lambda t}|a|$ for all $t\ge0$.
4. If $y\in M$ satisfies $d(\varphi_tx,\varphi_ty)\le\eta\,e^{-\lambda t}$ for all $t\ge0$, then $y\in P(x)$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Riemannian exponential map](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)

## Proof depends on

- [A smooth stable graph from forward orbits alone](../../../../Dynamics/smooth-dynamics/stable-manifold-theorem/a-smooth-stable-graph-from-forward-orbits.md), applied to a map on the space of continuous vector fields
- [Injectivity radius](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- C. Liverani, [*On contact Anosov flows*](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n3-p06.pdf), Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, Appendix A, p. 1299 (not read; unverified): background, for the integral manifolds of the splitting.
- The statement in this form and its proof are derived here.
