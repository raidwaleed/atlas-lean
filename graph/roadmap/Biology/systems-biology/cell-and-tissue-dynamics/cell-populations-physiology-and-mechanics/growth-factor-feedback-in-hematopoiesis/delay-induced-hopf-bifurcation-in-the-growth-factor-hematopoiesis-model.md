# Delay-induced Hopf bifurcation in the growth-factor hematopoiesis model

Consider the [stem cell–growth factor delay model](solutions-of-the-stem-cell-growth-factor-delay-model.md) with [admissible parameters](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md) and its positive steady state $(Q^*,M^*,E^*)$, which exists for $0\le\tau<\tau_{\max}$ if $\delta+g'(0)<\beta(0,f(0)/k)$, by [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis](cell-cycle-duration-and-positive-steady-states-with-apoptosis.md) and [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model without apoptosis](cell-cycle-duration-and-positive-steady-states-without-apoptosis.md); for $\gamma=0$ put $\tau_{\max}=+\infty$ here. Write $\beta'_1,\beta'_2$ for the partial derivatives of $\beta(Q,E)$ and set

$$
\begin{aligned}
A&=\delta+g'(Q^*)+\beta(Q^*,E^*)+\beta'_1(Q^*,E^*)Q^*, & B&=2e^{-\gamma\tau}\left[\beta(Q^*,E^*)+\beta'_1(Q^*,E^*)Q^*\right],\\
C&=\beta'_2(Q^*,E^*)Q^*, & D&=2e^{-\gamma\tau}\beta'_2(Q^*,E^*)Q^*,\\
G&=g'(Q^*), & H&=-f'(M^*).
\end{aligned}
$$

Assume that $\beta'_2(Q^*,E^*)>0$ and $f'(M^*)<0$ at every delay $\tau$ considered below. Then $C,D,G,H>0$. All six coefficients are functions of $\tau$; for $\gamma=0$ they are constant. The linearisation about the positive steady state is

$$
q'=-Aq(t)+Bq(t-\tau)-Ce(t)+De(t-\tau),\qquad m'=-\mu m+Gq,\qquad e'=-ke-Hm .
$$

**Stability without delay.** At $\tau=0$ all characteristic roots of the linearisation have negative real part if and only if

$$
(\mu+k)\left[\mu k+(A-B)(\mu+k+A-B)\right]>GH(D-C).
$$

In this case the positive steady state is locally asymptotically stable. If the reverse strict inequality holds, it is unstable.

**Hopf bifurcation in the cell-cycle duration.** The characteristic equation has the form $P(\lambda,\tau)+Q(\lambda,\tau)e^{-\lambda\tau}=0$ with $P$ a monic cubic and $Q$ a polynomial of degree at most two in $\lambda$, whose coefficients are functions of $\tau$. Purely imaginary roots $i\omega$ require $F(\omega,\tau):=|P(i\omega,\tau)|^2-|Q(i\omega,\tau)|^2=h(\omega^2,\tau)=0$ with $h$ a cubic in $z=\omega^2$. Let $I=[0,\bar\tau)$, with $0<\bar\tau\le\tau_{\max}$, be an interval such that $h(\cdot,\tau)$ has exactly one positive root $\omega^2(\tau)$, with $\omega(\tau)>0$, for every $\tau\in I$ (the source's interval $I$ of Section 3 asks only for a positive root), let $\theta(\tau)\in[0,2\pi)$ be the angle with $\cos\theta=-\operatorname{Re}(P/Q)$ and $\sin\theta=\operatorname{Im}(P/Q)$ evaluated at $(i\omega(\tau),\tau)$ (so that $e^{-i\theta}=-P/Q$, as $e^{-i\omega\tau}=-P/Q$ at a root), assume that $\omega$ and $\theta$ are continuous on $I$, and define

$$
S_n(\tau)=\tau-\frac{\theta(\tau)+2n\pi}{\omega(\tau)},\qquad n\in\mathbb{N}.
$$

Assume also that the $\tau=0$ stability inequality holds. Then:

1. If $S_0$ has no positive root in $I$, the positive steady state is locally asymptotically stable for every $\tau \in I$ (the source's Theorem 3.2(i) states stability for every $\tau \ge 0$, which requires $I$ to cover all delays where $h(\cdot,\tau)$ has a positive root; the source also allows several positive roots).
2. If $S_0$ has a positive root in $I$, let $\tau^*$ be the smallest one and suppose $S_0'(\tau^*)>0$. Then the steady state is locally asymptotically stable for $0\le\tau<\tau^*$, and if $\partial h/\partial z\,(\omega^2(\tau^*),\tau^*)>0$, a pair of simple purely imaginary roots $\pm i\omega(\tau^*)$ crosses into the right half-plane at $\tau=\tau^*$: the steady state loses stability there and is unstable for $\tau$ slightly larger than $\tau^*$. If $g$, $f$ and $\beta$ are also twice continuously differentiable for positive arguments, this is a Hopf bifurcation: there are nonconstant periodic solutions arbitrarily close to the steady state for delays arbitrarily close to $\tau^*$. The conclusion is local in $\tau$: later roots of the $S_n$ can produce further stability switches, and in the source's numerical example the steady state is destabilized near $\tau\approx1.4$ and becomes asymptotically stable again near $\tau\approx2.82$. The source's Theorem 3.2(ii) states instability for all $\tau\ge\tau^*$, which this example contradicts, so the page states only the local conclusion.

## Remarks

The assumption that $\beta'_2(Q^*,E^*)>0$ and $f'(M^*)<0$ is needed only to exclude $0$ as a characteristic root. For admissible parameters without this assumption, $C,D,H\ge0$ and $G>0$, the linearisation is the same, and

$$
K(\tau):=\mu k(A-B)+GH(D-C)\ge0 .
$$

If $K(\tau)=0$, then $0$ is a characteristic root at the delay $\tau$, $A=B$ and $CH=DH=0$, so $h(z,\tau)=z(z+\mu^2)(z+k^2)$ has no positive root. Hence $K(\tau)>0$ for every $\tau\in I$, and items 1 and 2 hold without this assumption. If $K(0)>0$, all that is said above on stability without delay holds too. If $K(0)=0$, the inequality at $\tau=0$ holds, and the positive steady state is locally asymptotically stable at $\tau=0$, although $0$ is a characteristic root: the linearisation does not decide this, but the function $\beta(Q,f(g(Q)/\mu)/k)-\delta-g(Q)/Q$ is strictly decreasing and vanishes at $Q^*$, and this gives a Lyapunov function.

Also when $g$, $f$ and $\beta$ are only continuously differentiable, as for all admissible parameters, the steady state in item 2 loses stability at $\tau^*$ through a Hopf bifurcation if $\partial h/\partial z\,(\omega^2(\tau^*),\tau^*)>0$: there are nonconstant periodic solutions arbitrarily close to the steady state for delays arbitrarily close to $\tau^*$. The reason is that the equation for periodic solutions of small amplitude, divided by the amplitude, is a small continuous perturbation of the characteristic equation on the imaginary axis, and the crossing of the roots $\pm i\omega(\tau^*)$ makes its solution persist.

## Expansion

At $\tau=0$ the characteristic polynomial is a cubic and the Routh–Hurwitz criterion yields the stated inequality. For $\tau>0$ and $\gamma>0$ the coefficients in general vary with $\tau$, so the classical analysis with fixed coefficients does not apply; instead one uses the Beretta–Kuang geometric criterion: $\pm i\omega(\tau^*)$ are characteristic roots at $\tau=\tau^*$ exactly when $S_n(\tau^*)=0$ for some $n$. If $\partial h/\partial z\ne0$ at $(\omega^2(\tau^*),\tau^*)$, they are simple, and the crossing direction satisfies $\operatorname{sign}\,\frac{d\operatorname{Re}\lambda}{d\tau}=\operatorname{sign}\,\frac{\partial h}{\partial z}\cdot\operatorname{sign}\,\frac{dS_n}{d\tau}$. By the inequality at $\tau=0$ there is no imaginary root at $\tau=0$, so $S_n(0)<0$ for every $n$. Since $S_n>S_{n+1}$, if $S_0$ has no root in $I$ none of the $S_n$ do. At a first root of $S_0$ with $dS_0/d\tau>0$ and $\partial h/\partial z>0$ stability is lost: for fixed coefficients the root moves to the right as the delay in the exponent grows, and $S_0(\tau)$ is the difference between $\tau$ and the delay at which the root is $i\omega(\tau)$. Under the assumption on $\beta'_2$ and $f'$, the number $0$ is never a characteristic root, since $P(0,\tau)+Q(0,\tau)=\mu k(A-B)+GH(D-C)>0$. Numerically, the resulting periodic solutions can have periods much longer than the cell-cycle duration, which the authors relate to periodic hematological diseases such as cyclical neutropenia.

## Depends on

- [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md)
- [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md)
- [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md)
- [Maximal cell-cycle duration in the stem cell–growth factor delay model](maximal-cell-cycle-duration-in-the-stem-cell-growth-factor-delay-model.md)
- [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model with apoptosis](cell-cycle-duration-and-positive-steady-states-with-apoptosis.md)
- [Cell-cycle duration and positive steady states of the stem cell–growth factor delay model without apoptosis](cell-cycle-duration-and-positive-steady-states-without-apoptosis.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../../Analysis/control-theory/transfer-functions-and-feedback/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 3 (Proposition 3.2, Theorems 3.1 and 3.2) and Sections 4–5. <https://doi.org/10.48550/arXiv.0904.2501>
