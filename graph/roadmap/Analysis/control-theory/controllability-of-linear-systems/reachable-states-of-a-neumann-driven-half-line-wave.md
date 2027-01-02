# Reachable states and the cost of a permanent displacement for a half-line wave

Let $c,T>0$. Start the real wave equation $u_{tt}=c^2u_{xx}$ on $x>0$ from zero displacement and velocity. Drive it by the increasing-coordinate endpoint derivative $u_x(0,t)=q(t)$, with real $q\in L^2(0,T)$ extended by zero outside that interval. Use the energy solution obtained by completing smooth boundary inputs: for smooth $q$ with compact support in $(0,T)$ the problem has exactly one solution $u$ with continuous partial derivatives up to order two on $[0,\infty)\times[0,\infty)$, and for each $t\ge0$ the map $q\mapsto(u(\cdot,t),u_t(\cdot,t))$ extends by continuity from these $q$ to all of $L^2(0,T)$, with values in $H^1(0,\infty)\times L^2(0,\infty)$, where $H^1=W^{1,2}$; for $q\in L^2(0,T)$, $(u(\cdot,t),u_t(\cdot,t))$ denotes the extended map's value and $u_x(\cdot,t)$ the weak derivative of $u(\cdot,t)$. Its states $(U,V)=(u(\cdot,T),u_t(\cdot,T))$ are exactly the pairs satisfying

$$
U\in H^1(0,\infty),\quad U=0\ \text{a.e. on }(cT,\infty),\qquad V=-cU',
$$

where $U'$ is the weak derivative of $U$. Every reachable pair has exactly one control up to equality almost everywhere: $q(s)=U'(c(T-s))$ for $0<s<T$. Its wave energy at and after time $T$ is $E=c^3\int_0^T q^2\,ds$, using $E=\tfrac12\int_0^\infty (u_t^2+c^2u_x^2)\,dx$. After the pulse, the displacement is constant on $0<x<c(t-T)$ with value $D=-c\int_0^T q(s)\,ds$. For a prescribed $D$, the least possible wave energy is $cD^2/T$, attained exactly by $q=-D/(cT)$ almost everywhere on $(0,T)$. This is a statement about energy, not the squared $L^2$ norm of the displacement: if $D\ne0$, the latter grows linearly after switch-off.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Wave Energy](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Classical Neumann-driven half-line wave from rest](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/boundary-profiles-for-waves-on-a-half-line/classical-neumann-driven-half-line-wave-from-rest.md): the classical solution, its formula and its uniqueness for smooth controls.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): with smooth cutoffs, smooth functions with compact support in $(0,T)$ are dense in $L^2(0,T)$.
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md): its one-set case gives a smooth cutoff with compact support in $(0,T)$ equal to $1$ on $[1/k,T-1/k]$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the cutoff approximation converges in $L^2(0,T)$.
- [Unique bounded extension of a bounded linear map from a dense subspace](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): defines the energy solution for $q\in L^2(0,T)$ from the bounded map on smooth controls.
- [Completeness of Sobolev spaces on open domains](../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): $H^1(0,\infty)$ is complete, and limits keep their weak derivatives.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): $L^2(0,\infty)$ is complete.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): the substitution $x=c(t-s)$ in the energy, the bounds and the controls.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the signed substitution $y=c(T-s)$ in $\int U'$, with absolute Jacobian $c$.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $Q(\tau)=\int_0^\tau q$ has derivative $q$ for continuous $q$.
- [Absolutely continuous representative of an interval Sobolev function](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/absolutely-continuous-representative-of-an-interval-sobolev-function.md): the absolutely continuous representative of $U$ and its increments, for the converse inclusion.
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): for smooth controls the classical $x$-derivative of $u(\cdot,t)$ is its weak derivative.

## Expansion

- Link a page for the equality case of the Cauchy–Schwarz inequality in $L^2(0,T)$: equality holds only for linearly dependent functions.
- Check the setting against Victor Ivrii, *Partial Differential Equations*, §2.6.1, Example 2.6.2(a), (2.6.13)–(2.6.16), printed p. 69.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=79), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.2(a), (2.6.13)–(2.6.16), printed p. 69, for the setting: the wave equation $u_{tt}=c^2u_{xx}$ on $x>0$ with zero initial displacement and velocity and the boundary condition $u_x(0,t)=q(t)$. The main result is derived here.
