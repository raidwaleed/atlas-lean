# Uniform occupation control and tightness for moving diffusion starts

Fix $d\ge 1$. On $[0,\infty)\times\mathbb R^d$ let $b$ be Borel with values in $\mathbb R^d$ and $|b|\le M$, and let $a$ be continuous with values in the symmetric $d\times d$ matrices. Assume $\lambda I\le a\le\Lambda I$ for constants $0 < \lambda\le\Lambda < \infty$ and $M < \infty$.

For $(s_n,x_n)\to(s,x)$ in $[0,\infty)\times\mathbb R^d$, let $P_n$ solve the Stroock–Varadhan martingale problem for $(b,a)$ from $(s_n,x_n)$. The coordinate process $X$ equals $x_n$ through time $s_n$ almost surely under $P_n$. The laws $P_n$ are tight on $C([0,\infty),\mathbb R^d)$ with uniform convergence on compact time intervals.

Fix $T,R>0$, write $B_R=\{y:|y| < R\}$, and set

$$
\tau_{n,R}=\inf\{t\ge s_n:|X_t|\ge R\},\qquad Q_{T,R}=[0,T]\times B_R.
$$

An empty infimum is infinite. Integrals below are zero if the upper endpoint is at or before $s_n$. For $p=d+2$ there is a finite constant $C_{T,R}$, independent of $n$ and $h$, such that every nonnegative Borel function $h$ on space-time satisfies

$$
\sup_n \mathbb E_{P_n}\int_{s_n}^{T\wedge\tau_{n,R}} h(t,X_t)\,dt
\le C_{T,R}\,\|h\|_{L^p(Q_{T,R})},
$$

where the norm uses Lebesgue measure. There are continuous vector fields $b_j$ on space-time with $|b_j|\le M$ such that for every $T,R>0$,

$$
\|b-b_j\|_{L^p(Q_{T,R})}\longrightarrow 0,\qquad
\sup_n\mathbb E_{P_n}\int_{s_n}^{T\wedge\tau_{n,R}} |b-b_j|(t,X_t)\,dt\longrightarrow 0.
$$

Both expected time integrals exclude the deterministic prefix before $s_n$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Tight family of probability measures](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Equivalence of weak SDE solutions and the Stroock–Varadhan martingale problem](equivalence-weak-sde-and-martingale-problem.md), after shifting each starting time to zero.
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Kolmogorov–Chentsov tightness for continuous real paths](../../../convergence-of-measures/kolmogorov-chentsov-tightness/tightness-from-increment-moments.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Duhamel formula for the forced heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/duhamel-formula-for-the-forced-heat-equation.md)
- [Point evaluation of the Gaussian heat potential](point-evaluation-of-the-gaussian-heat-potential.md)
- [A uniform space Hessian bound for the Gaussian heat potential](space-hessian-bound-for-the-heat-potential.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [The integral representation of the dual of $L^p$](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)

## Related results

- [An occupation bound for a nearly constant diffusion matrix](occupation-bound-for-a-nearly-constant-diffusion.md), for zero drift and a single comparison matrix.
- [Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients](existence-for-continuous-coefficients-by-approximation.md), for approximation from a fixed start.

## Sources

The tightness and stopped occupation estimates are derived here. The following references are included only for the diffusion setting.

- D. W. Stroock and S. R. S. Varadhan, [*Multidimensional Diffusion Processes*](https://link.springer.com/book/10.1007/3-540-28999-2), Classics in Mathematics, Springer (2006), Chapter 7, Theorem 7.2.1 (not read; unverified), and Chapter 6, Theorem 6.2.2 (not read; unverified).
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://link.springer.com/book/10.1007/978-1-4612-0949-2), 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), Chapter 5, Section 5.4, Theorem 5.4.28 (not read; unverified).
