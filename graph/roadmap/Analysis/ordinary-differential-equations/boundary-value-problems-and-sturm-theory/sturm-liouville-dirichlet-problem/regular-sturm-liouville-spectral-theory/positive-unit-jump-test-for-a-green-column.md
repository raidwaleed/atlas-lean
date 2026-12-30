# Positive unit jump test for a Robin Green column

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a real $E$ and an interior point $s$. Let $C$ be a real continuous function, smooth up to $s$ from each side.

The energy $E$ lies strictly below the first eigenvalue and $C=G(\cdot,s)$ for the kernel of $(H-E)^{-1}$ if and only if $C$ is strictly positive on $[L,R]$, satisfies both Robin conditions and $(pC')'=(q-E)C$ off $s$, and has flux jump

$$p(s)\big(C'(s-)-C'(s+)\big)=1.$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md), here with weight $r=1$ on $[L,R]$ and both boundary angles in $(0,\pi)$: $\alpha$ is the cotangent of the left angle and $\beta$ minus the cotangent of the right angle.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)

## Proof depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)
- [Regular Sturm–Liouville equation](regular-equation.md)
- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): extend the state matrix continuously outside the interval.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [A cutoff that rises from zero to one](../../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md): use the smooth transition with values in $[0,1]$ (Mathlib, `Real.smoothTransition.contDiff`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.le_one`, `Real.smoothTransition.zero_of_nonpos`, `Real.smoothTransition.one_of_one_le`).
- Integration by parts on each branch (Mathlib, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`).

## Expansion

Check the differential expression and weight convention against the cited equations.

- Form bound below the first eigenvalue: $Q(f)-E\|f\|_2^2\ge(E_0-E)\|f\|_2^2$ for every real function in the form domain, with $E_0$ the first eigenvalue.
- Picone identity for the shifted quadratic form, with a positive solution on each side of an interior point that satisfies both Robin conditions.
- Positivity certificate: such a positive piecewise solution with a positive jump of $pf'$ at the interior point puts $E$ below the first eigenvalue.
- Positivity of the Green kernel below the first eigenvalue: both boundary solutions are positive and their modified Wronskian is positive.
- Characterization of a Green column as the piecewise solution satisfying both conditions with a unit jump of $pf'$ at its source.

For necessity it suffices to pass the form bound to a boundary solution cut off at a zero and to two solutions joined continuously at $s$. Smooth each corner on a shrinking interval with bounded first derivatives. For sufficiency, the shifted form at $f$ is the sum of $\int_L^R pC^2|(f/C)'|^2$ and $|f(s)|^2/C(s)$. Apply this to a first eigenfunction.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the Sturm–Liouville differential expression, used here with weight one.

The main result is derived here.

- Mathlib, [smooth transition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147-L209).
- Mathlib, [integration by parts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L110-L116).
