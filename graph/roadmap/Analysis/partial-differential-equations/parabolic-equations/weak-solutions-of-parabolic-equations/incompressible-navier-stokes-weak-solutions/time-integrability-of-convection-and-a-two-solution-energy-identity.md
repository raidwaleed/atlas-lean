# Time integrability of convection and a two-solution energy identity

Let $U\subseteq\mathbb R^2$ be bounded and open with Lipschitz boundary,
and let $T,\nu>0$. Let $H$ and $V$ be the closures of the smooth compactly
supported divergence-free vector fields on $U$ in $L^2(U;\mathbb R^2)$ and
$H^1_0(U;\mathbb R^2)$, respectively. Use $\|v\|_H=\|v\|_2$ and
$\|v\|_V=\|\nabla v\|_2$, with the Frobenius norm on gradients. Write
$V'$ for the continuous real dual and $\langle\cdot,\cdot\rangle$ for
its pairing with $V$. Identify $h\in H$ with $v\mapsto(h,v)_H$ in $V'$.

For $i=1,2$, let $u_i$ be a no-slip Leray–Hopf solution on $[0,T]$ with
viscosity $\nu$, initial velocity $u_i(0)\in H$ and force
$f_i\in L^2(0,T;V')$. Take the weakly continuous representatives.
For $a,v,z\in V$ put

$$
b(a,v,z)=\int_U ((a\cdot\nabla)v)\cdot z\,dx,\qquad
\langle B(a),z\rangle=b(a,a,z).
$$

Then $B(u_i)$ and the distributional time derivative $u_i'$ belong to
$L^2(0,T;V')$, and $u_i\in C([0,T];H)$ for each $i$. Here
$\langle u_i',v\rangle$ is the derivative of $(u_i,v)_H$ in distributions
on $(0,T)$ for each $v\in V$. Put $w=u_1-u_2$ and $g=f_1-f_2$.
The function $t\mapsto\|w(t)\|_H^2$ is absolutely
continuous on $[0,T]$ and satisfies, almost everywhere in time,

$$
\frac12\frac{d}{dt}\|w\|_H^2+\nu\|w\|_V^2
=\langle g,w\rangle-b(w,u_2,w).
$$

For every $0\le s\le t\le T$,

$$
\begin{aligned}
&\frac12\bigl(\|w(t)\|_H^2-\|w(s)\|_H^2\bigr)+\nu\int_s^t\|w(r)\|_V^2\,dr\\
&\qquad=\int_s^t\bigl(\langle g(r),w(r)\rangle-b(w(r),u_2(r),w(r))\bigr)\,dr.
\end{aligned}
$$

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md)
- [The no-slip trilinear form and convection operator](no-slip-trilinear-form.md)
- [Absolute continuity on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Poincaré inequality for zero boundary values](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md), applied to each velocity component.
- [Solenoidal Lions–Magenes continuity and energy identity](solenoidal-lions-magenes.md)
- [Hölder's inequality](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md) and preservation of [strong measurability](../../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md) under continuous maps.
- [Almost-everywhere derivative of an interval integral](../../../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md) and absolute continuity of indefinite integrals of integrable functions.

## Expansion

Extend the weak equation from smooth solenoidal tests to $V$. Identify the
continuous representatives at every time, including both endpoints, before
using the difference equation on an arbitrary subinterval.

## Sources

- [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md) and [divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md), for the weak equation and norm conventions only. The time regularity and the energy identity for the difference are derived here.
