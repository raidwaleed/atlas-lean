# Robin problem from the diagonal and a normalized Green column

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a known energy $E$ strictly below the first eigenvalue. Write $G(x,y)$ for the continuous kernel of $(H-E)^{-1}$. The source positions, spatial coordinate and normalization of the Green function are known. Smoothness on a closed interval means smooth extendibility across its endpoints; at a column's own source we distinguish its two smooth one-sided branches.

Given a known interior $s$, measure $d(x)=G(x,x)$ and $w(x)=G(x,s)/G(s,s)$. Both coefficients and both Robin conditions are determined on the **whole** interval. The exact range consists of smooth $d>0$ and positive continuous $w$, smooth on each side of $s$, with $w(s)=1$, for which

$$k(x)=\operatorname{sgn}(s-x)\left(2\frac{w'(x)}{w(x)}-\frac{d'(x)}{d(x)}\right),\quad x\ne s,$$

extends to one smooth, strictly positive function on $[L,R]$. Put $v=\sqrt d$. Then

$$p=1/(dk),\qquad q=E+(pv')'/v+1/(4pd^2),$$

$$\alpha=p(L)v'(L)/v(L)+1/(2d(L)),\qquad \beta=-p(R)v'(R)/v(R)+1/(2d(R)).$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md), here with weight $r=1$ on $[L,R]$ and both boundary angles in $(0,\pi)$: $\alpha$ is the cotangent of the left angle and $\beta$ minus the cotangent of the right angle.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)

## Proof depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)
- [Positive unit jump test for a Robin Green column](positive-unit-jump-test-for-a-green-column.md)
- [Regular Sturm–Liouville equation](regular-equation.md)
- Differentiating an integral with variable upper limit (Mathlib, `intervalIntegral.integral_hasDerivAt_right`).

## Expansion

Check the differential expression and weight convention against the cited equations.

- Recovery of the two boundary solutions from the diagonal $d$ and the function $k=1/(pd)$, in the form $\sqrt d\,e^{\pm\frac12\int_s^x k}$ up to constants.

Check that the two solutions have modified Wronskian one and that their product is $d$. On the left the normalized column has the logarithmic derivative of the first solution, and on the right that of the second.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the Sturm–Liouville differential expression, used here with weight one.

The main result is derived here.

- Mathlib, [differentiation at the upper limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L728).
