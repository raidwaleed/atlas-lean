# One absolute Green column does not determine the Robin problem

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a known energy $E$ strictly below the first eigenvalue. Write $G(x,y)$ for the continuous kernel of $(H-E)^{-1}$. The source positions, spatial coordinate and normalization of the Green function are known. Smoothness on a closed interval means smooth extendibility across its endpoints; at a column's own source we distinguish its two smooth one-sided branches.

For a fixed interior source $s$, even the absolute column $C(x)=G(x,s)$ does not in general determine the system $(p,q,\alpha,\beta)$ on the whole interval.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md), here with weight $r=1$ on $[L,R]$ and both boundary angles in $(0,\pi)$: $\alpha$ is the cotangent of the left angle and $\beta$ minus the cotangent of the right angle.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)

## Proof depends on

- [Positive unit jump test for a Robin Green column](positive-unit-jump-test-for-a-green-column.md)
- [A cutoff that rises from zero to one](../../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md): use the smooth transition with values in $[0,1]$ (Mathlib, `Real.smoothTransition.contDiff`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.le_one`, `Real.smoothTransition.zero_of_nonpos`, `Real.smoothTransition.one_of_one_le`).

## Expansion

Check the differential expression and weight convention against the cited equations. Use $C(x)=e^{-|x-s|}/2$. Compare $p=1$ with a smooth positive $p$ equal to one near $s$ but larger near $R$. Recover $q$ from the equation on the two branches and check that the jump is unchanged.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the Sturm–Liouville differential expression, used here with weight one.

The main result is derived here.

- Mathlib, [smooth transition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147-L209).
