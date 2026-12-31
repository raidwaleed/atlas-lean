# The temporal displacement of a contact Anosov flow is not zero

Let $\varphi_t$ be a smooth [contact Anosov flow](contact-anosov-flow.md) with contact form $\alpha$ on a closed connected manifold $M$, let $x_0\in M$, and let $\theta:A\times B\to\mathbb R$ be the temporal displacement on a [product neighborhood](product-structure-of-volume-for-an-anosov-flow.md) of $x_0$. For all vectors $v_u\in E_u(x_0)$ and $v_s\in E_s(x_0)$ there are points $u_r\in A$ and $q_r\in B$ for small $r>0$ with $u_r,q_r\to x_0$ and

$$
\theta(u_r,q_r)=-r^2\bigl(d\alpha(v_u,v_s)+o(1)\bigr)\qquad(r\to0).
$$

There are $v_u,v_s$ with $d\alpha(v_u,v_s)\ne0$. So in every neighborhood of $x_0$ in $B$ there are a nonempty open set $O\subseteq B$ and a point $u_1\in A$ with $\theta(u_1,q)\ne0$ for all $q\in O$, while $\theta(x_0,q)=0$.

## Depends on

- [Contact Anosov flow](contact-anosov-flow.md)
- [Product structure of volume near a point of an Anosov flow](product-structure-of-volume-for-an-anosov-flow.md), for the function $\theta$

## Proof depends on

- [Restrictions of the contact form and its derivative to Anosov leaves](contact-form-on-strong-and-weak-leaves.md)
- [Strong and weak foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md), for the continuity of the tangent spaces of the leaves

## Related results

- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): the proof uses the formula for a cone that is parametrized by squares. Squares have corners, so the formula is verified directly in this case

## Expansion

Compare the formula with the literature on the temporal function of contact Anosov flows, for example the article cited below.

## Sources

- A. Katok, with K. Burns, *Infinitesimal Lyapunov functions, invariant cone families and stochastic properties of smooth dynamical systems*, Ergodic Theory and Dynamical Systems 14 (1994), 757–785 (not read; unverified), as background.

The statement in this form and its proof are derived here.
