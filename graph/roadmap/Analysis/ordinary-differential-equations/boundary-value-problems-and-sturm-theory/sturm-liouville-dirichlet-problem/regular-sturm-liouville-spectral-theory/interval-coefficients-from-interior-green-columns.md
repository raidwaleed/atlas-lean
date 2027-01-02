# Interval coefficients from interior Green columns

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a known energy $E$ strictly below the first eigenvalue. Write $G(x,y)$ for the continuous kernel of $(H-E)^{-1}$. The source positions, spatial coordinate and normalization of the Green function are known. Smoothness on a closed interval means smooth extendibility across its endpoints; at a column's own source we distinguish its two smooth one-sided branches.

At distinct interior points $a=y_1<\cdots<y_m=b$, $m\ge2$, record $C_j(x)=G(x,y_j)$ for every $x$. The unknown coefficients are determined throughout $[a,b]$, but on each exterior interval the leading coefficient is free, subject only to positivity, smoothness and matching the recovered coefficient at the hull. Here is an exact data test, including intermediate columns and the exterior pieces:

1. Require real, strictly positive, continuous columns, smooth on either side of their own source. Put $U=C_m$ restricted to $[L,b]$, $V=C_1$ restricted to $[a,R]$. Require $U(a)=V(b)=h>0$.
2. Require $J=U'V-UV'>0$ on $[a,b]$, using the displayed branches at the ends. There recover

$$p=h/J,\qquad q=E+(pU')'/U=E+(pV')'/V.$$

3. For **every** measured source $y_j$ and all $x\in[L,R]$ require

$$C_j(x)=U(\min(x,y_j))V(\max(x,y_j))/h.$$

These tests are sufficient. All partners, that is, all systems $(p,q,\alpha,\beta)$ as above (with $E$ below their first eigenvalue) that produce the recorded columns, are obtained by extending the recovered $p$ to any smooth positive function on $[L,R]$, then setting $q=E+(pU')'/U$ on $[L,b]$ and $q=E+(pV')'/V$ on $[a,R]$. The Robin coefficients are necessarily $\alpha=p(L)U'(L)/U(L)$ and $\beta=-p(R)V'(R)/V(R)$. In particular, for realizable records (those produced by some such system) the columns at the two extremes already predict all the interior columns.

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
- [A cutoff that rises from zero to one](../../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md): use the smooth transition with values in $[0,1]$ (Mathlib, `Real.smoothTransition.contDiff`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.le_one`, `Real.smoothTransition.zero_of_nonpos`, `Real.smoothTransition.one_of_one_le`).

## Expansion

Check the differential expression and weight convention against the cited equations.

- Smooth positive extension to $[L,R]$ of a smooth positive function given near a closed subinterval.

Differentiate $pJ=h$ on the hull to compare the two formulas for $q$. Check the unit jump and both boundary conditions for every recorded column, including the extreme two.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the Sturm–Liouville differential expression, used here with weight one.

The main result is derived here.

- Mathlib, [smooth transition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147-L209).
