# Turning-point stability and fixed-position failure for force reconstruction

Fix $0<E_*<\infty$ and let $I=(-\sqrt{E_*},\sqrt{E_*})$. Consider two unit-mass wells
$V(X(u))=u^2$ and $\widetilde V(\widetilde X(u))=u^2$, where $X,\widetilde X$ are
real $C^2$ diffeomorphisms of $I$ onto their respective images with positive derivatives.
For the motion $\ddot x=-V'(x)$ at energy $0<E=\dot x^2/2+V(x)<E_*$, write $T(E)$ for the
least positive phase return time and $M(E)$ for the time average of position over one
circuit. Set $J=TM$ and $x_\pm(E)=X(\pm\sqrt E)$. Use the same spatial coordinate
for the second well and denote its quantities by tildes. At zero use the continuous limits
$T(0)=\pi\sqrt2\,X'(0)$ and $M(0)=x_\pm(0)=X(0)$, and likewise for the second well.

Let $0\le E_0<E_*$. Assume $X',\widetilde X'\ge m>0$ on $[-\sqrt{E_0},\sqrt{E_0}]$
and that both turning midpoints $(x_++x_-)/2$ and $(\widetilde x_++\widetilde x_-)/2$
have absolute value at most $B$ on $[0,E_0]$. With supremum norms on this energy interval set

$$
\delta_T=\|T-\widetilde T\|_\infty,\qquad
\delta_J=\|J-\widetilde J\|_\infty.
$$

Then the turning positions satisfy

$$
\max_{\pm}\|x_\pm-\widetilde x_\pm\|_\infty
\le \frac{\delta_J+B\delta_T}{\pi\sqrt2\,m}
+\frac{\sqrt{E_0}}{\pi\sqrt2}\,\delta_T.
$$

The force need not converge even at a fixed interior position. For each $E_*$ there are
a smooth well $V$ and smooth wells $V_n$ of this class with a common positive lower
bound on the coordinate derivatives and uniformly bounded turning midpoints, such that

$$
T_n=T,\qquad \sup_{0\le E<E_*}|M_n(E)-M(E)|\longrightarrow0,
\qquad \inf_{n\ge1}|V_n'(x_0)-V'(x_0)|>0
$$

for some single $x_0$ interior to every swept interval, including that of $V$.

## Depends on

- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Diffeomorphism of class C^n](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Is Periodic Orbit](../stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Paired Abel inversion and the realizable range for a potential well](paired-abel-inversion-and-the-realizable-range-for-a-potential-well.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md)
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

Distinguish the control of the midpoint near zero energy from that of the half-width. For force reconstruction, compare the forces at the same physical position throughout the sequence.

## Sources

The stability bound and the failure of force convergence are derived here. The reference is for Hamilton’s equations and the kinetic-plus-potential convention only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319 (not read; unverified).
