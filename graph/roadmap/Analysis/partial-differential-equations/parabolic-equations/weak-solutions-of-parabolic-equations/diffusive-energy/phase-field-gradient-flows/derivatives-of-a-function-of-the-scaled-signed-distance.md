# Derivatives of a function of the scaled signed distance to an evolving hypersurface

Let $n\ge2$ and $T>0$. For $0<t<T$ let $\Omega_t^+\subset\mathbb R^n$ be an open set with boundary $\Gamma_t$, and let $d(x,t)$ be the signed distance to $\Gamma_t$: the distance of $x$ from $\Gamma_t$ if $x\in\overline{\Omega_t^+}$, and minus this distance otherwise. Suppose that every $\Gamma_t$ is a smooth closed hypersurface, that $\Omega_t^+$ lies on one side of it near each of its points, and that $d$ is smooth on an open set $U\subseteq\mathbb R^n\times(0,T)$ that contains all $(y,t)$ with $y\in\Gamma_t$.

On $\Gamma_t$ let $\nu$ be the unit normal that points out of $\Omega_t^+$, and let $\kappa$ be the sum of the principal curvatures, positive if $\Omega_t^+$ is convex, that is, the [mean curvature](../../../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md) of $\Gamma_t$ as a level set of $-d(\cdot,t)$. Let $V$ be the normal velocity in the direction $\nu$: $V(y(t),t)=y'(t)\cdot\nu(y(t),t)$ for every $C^1$ path with $y(t)\in\Gamma_t$, and suppose that such a path goes through every point of $\Gamma_t$.

1. On $U$ one has $|\nabla d|=1$ and $\nabla^2d\,\nabla d=0$. On $\Gamma_t$

    $$
    \nabla d=-\nu,\qquad\Delta d=-\kappa,\qquad\partial_td=V .
    $$

2. Let $g(x,t,z)$ be smooth on $U\times\mathbb R$ with $\nabla_xg\cdot\nabla d=0$, that is, constant along the normals, and let $\varepsilon>0$. Then $G(x,t)=g(x,t,d(x,t)/\varepsilon)$ satisfies on $U$, with $z=d(x,t)/\varepsilon$ in the derivatives of $g$,

    $$
    \partial_tG=\varepsilon^{-1}g_z\,\partial_td+g_t,\qquad
    \Delta G=\varepsilon^{-2}g_{zz}+\varepsilon^{-1}g_z\,\Delta d+\Delta_xg .
    $$

3. Let $y\in\Gamma_t$ and $z\in\mathbb R$. For all small $\varepsilon>0$ the point $x_\varepsilon=y-\varepsilon z\,\nu(y,t)$ has the signed distance $d(x_\varepsilon,t)=\varepsilon z$, and

    $$
    \Delta d(x_\varepsilon,t)=-\kappa(y,t)+O(\varepsilon),\qquad\partial_td(x_\varepsilon,t)=V(y,t)+O(\varepsilon)\qquad(\varepsilon\to0).
    $$

## Depends on

- [Mean curvature of a level set](../../../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md), for the sign and the normalization of $\kappa$

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../../Topology/metric-spaces/distance-to-a-set.md), for the bound $|\nabla d|\le1$
- [Mean curvature of a level set](../../../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
