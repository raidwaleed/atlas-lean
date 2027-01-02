# Paired Abel inversion and the realizable range for a potential well

Fix $0<E_*<\infty$ and let $I=(-\sqrt{E_*},\sqrt{E_*})$. Consider a unit-mass particle
with $\ddot x=-V'(x)$ and energy $\dot x^2/2+V(x)$. A well on the swept interval $X(I)$
is specified by a real $C^2$ diffeomorphism $X:I\to X(I)$ with $X'>0$ and

$$
V(X(u))=u^2.
$$

The coordinate $u$ is the signed square root of the potential. The bottom $X(0)$ need not
be the spatial origin. For $0<E<E_*$ the energy orbit is periodic. Let $T(E)$ be its
least positive return time to the same position and velocity, $M(E)$ the time average
of position over one circuit in a fixed spatial coordinate, and $J(E)=T(E)M(E)$.
These records extend continuously to zero with

$$
T(0)=\pi\sqrt 2\,X'(0),\qquad M(0)=X(0).
$$

For a continuous real record $g$ on $[0,E_*)$ put

$$
(\mathcal A g)(E)=\int_0^E\frac{g(e)}{\sqrt{E-e}}\,de,\qquad
W=\frac{\mathcal A T}{\pi\sqrt2},\qquad H=\frac{\mathcal A J}{\pi\sqrt2}.
$$

The right and left turning positions $x_\pm(E)=X(\pm\sqrt E)$ satisfy, for $0<E<E_*$,

$$
W=x_+-x_-,\qquad H=\frac{x_+^2-x_-^2}{2},\qquad
x_\pm=\frac HW\pm\frac W2.
$$

Thus $H/W$ is the midpoint of the turns, not in general the time average $M$.
The pair $(T,M)$ determines $V$ throughout $X(I)$. Two admissible coordinates
on $I$ have the same period record exactly when their difference is even.

Conversely, take any continuous real $T,M$ on $[0,E_*)$ with $T>0$, and form $J,W,H$
as above. Then $W(E)>0$ for $E>0$. The pair is realizable exactly when the function

$$
X(u)=\frac{H(u^2)}{W(u^2)}+\operatorname{sgn}(u)\frac{W(u^2)}{2}
\quad(u\in I\setminus\{0\}),\qquad X(0)=M(0)
$$

is $C^2$ on all of $I$ with strictly positive derivative everywhere. In that case the
reconstructed potential is $V(x)=(X^{-1}(x))^2$.

## Depends on

- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Diffeomorphism of class C^n](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Is Periodic Orbit](../stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md)
- [Uniqueness from an interior time on a closed interval](../existence-and-uniqueness-of-solutions/picard-iteration/uniqueness-from-an-interior-time-on-a-closed-interval.md)
- [Work of a conservative force equals the potential decrease](../../../Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md)
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [For $h$ integrable on every window $[-\sqrt E,\sqrt E]$, the Abel operator sends $G(e)=\int_{-\sqrt e}^{\sqrt e}h(u)(e-u^2)^{-1/2}\,du$ to $\pi\int_{-\sqrt E}^{\sqrt E}h$](../../real-functions/integration/abel-transform-of-a-symmetric-window-integral.md)
- [Applying the Abel operator $\mathcal Ag(E)=\int_0^Eg(e)(E-e)^{-1/2}\,de$ twice gives $\pi\int_0^Eg$, so $\mathcal A$ is injective on continuous functions](../../real-functions/integration/abel-operator-applied-twice-integrates.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Separate the circuit integrals for $T$ and $J$ from the range test for continuous records. Include the limit at the bottom and the freedom left by the period alone.

## Sources

The paired inversion and the range criterion are derived here. The reference is for Hamilton’s equations and the kinetic-plus-potential convention only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319 (not read; unverified).
