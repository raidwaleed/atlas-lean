# Exact exterior energy with a moving spherical boundary

Let $R>0$ and let $f,g:[0,\infty)\to\mathbb R$ be such that $x\mapsto f(|x|)$ and
$x\mapsto g(|x|)$ are smooth on $\mathbb R^3$ and supported in $|x|\le R$. Let
$u\in C^2(\mathbb R\times\mathbb R^3)$ be the real solution of $u_{tt}=\Delta_xu$
with $u(0,x)=f(|x|)$ and $u_t(0,x)=g(|x|)$. Write

$$
F(s)=\tfrac12 s f(|s|)+\tfrac12\int_s^\infty y g(|y|)\,dy,\qquad s\in\mathbb R.
$$

Fix $a\in\mathbb R$. For $t>\max(R,-a)$ and $r=|x|\ge t+a$, the energy density is

$$
e(t,x)=\tfrac12\bigl(|u_t(t,x)|^2+|\nabla_x u(t,x)|^2\bigr)
=\frac{1}{r^2}\left(|F'(r-t)|^2-\frac12\frac{d}{dr}\left(\frac{|F(r-t)|^2}{r}\right)\right).
$$

The energy outside the sphere of radius $t+a$ is

$$
E_a(t)=\int_{|x|>t+a} e(t,x)\,dx
=4\pi\int_a^\infty |F'(s)|^2\,ds+\frac{2\pi |F(a)|^2}{t+a}.
$$

If $F(a)\ne0$, then $E_a(t)$ decreases strictly to the first term on the right as
$t\to\infty$. If $F(a)=0$, then $E_a(t)$ equals that limit for every $t>\max(R,-a)$.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Energy density and flux of a classical scalar wave](../classical-wave-energy-conservation/energy-density-and-flux-of-a-classical-wave.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Reduction of compact radial waves to a single outgoing profile](reduction-of-compact-radial-waves-to-a-single-outgoing-profile.md)
- [Change of variables to spherical coordinates](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Distinguish the pointwise energy density from its integral over the exterior region, including the contribution at the moving sphere for negative as well as positive shifts.

## Remarks

The source's claims beyond the statement above.

- The radial profile description of exterior energy includes a trace term from integration by parts. T. Duyckaerts, C. Kenig and F. Merle, *Universality of blow-up profile for small radial type II blow-up solutions of the energy-critical wave equation*, J. Eur. Math. Soc. 13 (2011), 533–599, proof of Lemma 4.2, (4.4), p. 554, and proof of Corollary 4.3, (4.8), p. 556 (not read; unverified).
- The boundary contribution decays along the exterior cone. C. Kenig, A. Lawrie, B. Liu and W. Schlag, *Channels of energy for the linear radial wave equation*, Adv. Math. 285 (2015), 877–936, §1, (4)–(6), p. 2 of arXiv:1409.3643v1 (not read; unverified).

## Sources

The density formula in terms of $F$, the exact correction and the alternative between strict decrease and constancy are derived here. The reference is for the local energy convention only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), equation (9.2.2), printed p. 289 (not read; unverified).
