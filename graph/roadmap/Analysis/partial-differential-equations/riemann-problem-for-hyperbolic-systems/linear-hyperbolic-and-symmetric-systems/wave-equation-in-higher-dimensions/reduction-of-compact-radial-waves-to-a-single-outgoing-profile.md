# Reduction of compact radial waves to a single outgoing profile

Let $R>0$ and let $f,g:[0,\infty)\to\mathbb R$ be such that $x\mapsto f(|x|)$ and
$x\mapsto g(|x|)$ are smooth on $\mathbb R^3$ and supported in $|x|\le R$. The Cauchy problem

$$
u_{tt}=\Delta_x u,\qquad u(0,x)=f(|x|),\qquad u_t(0,x)=g(|x|)
$$

has a unique real solution $u\in C^2(\mathbb R\times\mathbb R^3)$. Write
$U(t,s)=u(t,(s,0,0))$ for $s\in\mathbb R$. Then $u(t,x)=U(t,|x|)$, and $U$ is even in $s$.
The odd function $W(t,s)=sU(t,s)$ is a classical wave on the whole line, including at $s=0$:

$$
W_{tt}=W_{ss},\qquad W(0,s)=s f(|s|),\qquad W_t(0,s)=s g(|s|).
$$

Define the outgoing profile on $\mathbb R$ by

$$
F(q)=\tfrac12 q f(|q|)+\tfrac12\int_q^\infty y g(|y|)\,dy.
$$

Then $F$ is smooth and supported in $[-R,R]$. For every $t>0$ and $s\in\mathbb R$
with $s+t>R$, one has $W(t,s)=F(s-t)$, including when $s-t<0$.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Classical solution of the Cauchy problem for the wave equation on the line](../../../wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md)
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md)
- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md)
- [Half-line equation for radius-weighted wave means](spherical-means-and-the-half-line-wave-equation/half-line-equation-for-radius-weighted-wave-means.md)
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

Separate the identification of the spherical mean with the radial solution from the odd extension through the center and the formula on the outgoing region.

## Sources

The reduction and the formula for $F$ are derived here. The reference gives context for the radial profile convention only.

- T. Duyckaerts, C. Kenig and F. Merle, *Universality of blow-up profile for small radial type II blow-up solutions of the energy-critical wave equation*, J. Eur. Math. Soc. 13 (2011), 533–599, proof of Lemma 4.2, (4.4), p. 554, and proof of Corollary 4.3, (4.8), p. 556 (not read; unverified).
