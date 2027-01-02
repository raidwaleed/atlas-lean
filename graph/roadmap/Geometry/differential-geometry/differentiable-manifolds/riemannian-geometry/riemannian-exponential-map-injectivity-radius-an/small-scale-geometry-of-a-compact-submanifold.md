# Small-scale geometry of a compact submanifold

Let $M\subset\mathbb R^N$ be a compact connected smooth submanifold without boundary, of dimension $m\ge1$, with the induced Riemannian metric, the intrinsic distance $d$, the exponential maps $\exp_x\colon T_xM\to M$ and the Riemannian volume $V$. There are positive constants $\rho,c_0,C$ that depend on $M$ only, such that $\exp_x$ is a diffeomorphism from the ball of radius $2\rho$ in $T_xM$ onto its image for every $x\in M$, and the following holds.

1. For all $x,y\in M$ with $d(x,y)\le\rho$

    $$
    d(x,y)-C\,d(x,y)^2\le|x-y|\le d(x,y).
    $$

    If $|x-y|<c_0$, then $d(x,y)\le\min\bigl\{\rho,\tfrac43|x-y|\bigr\}$.
2. For every $x\in M$ and every bounded measurable function $h$ on $M$ that vanishes outside $\{y:d(x,y)<\rho\}$

    $$
    \int_Mh\,dV=\int_{v\in T_xM,\,|v|<\rho}h(\exp_xv)\,J_x(v)\,dv,\qquad|J_x(v)-1|\le C|v| .
    $$

3. For every $f\in C^2(M)$ there is a constant $C_f$, which depends on $M$ and on bounds for $f$ and its first two derivatives, such that

    $$
    |f(\exp_xv)-f(x)-\langle\nabla f(x),v\rangle|\le C_f|v|^2\qquad(x\in M,\ v\in T_xM,\ |v|\le\rho).
    $$

## Depends on

- [Is Riemannian Exp](is-riemannian-exp.md)
- [Injectivity Radius](injectivity-radius.md)
- [Riemannian volume](../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [The differential at zero and normal neighbourhoods](normal-coordinates/differential-at-zero.md)
- [Distance from the centre of a normal ball](radial-minimisation/distance-from-the-centre.md), for $d(x,\exp_xv)=|v|$
- [Gauss’s lemma on the domain of the exponential](radial-minimisation/radial-gauss-lemma.md), for the length of curves in a normal ball and of curves that leave it
- [Inverse function theorem on manifolds](../../diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md), for $(x,v)\mapsto(x,\exp_xv)$ near the zero section

## Expansion

Find places in textbooks for the three estimates, and cite them with exact locators.

## Sources

- The statement in this form and its proof are derived here.
