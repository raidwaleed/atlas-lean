# Weak continuity of the unique diffusion with Borel drift

Let $d\ge 1$. On $[0,\infty)\times\mathbb R^d$ let $b$ be a bounded Borel vector field and $a$ a bounded continuous field of symmetric $d\times d$ matrices. Suppose that for some $\lambda>0$,

$$
\langle \xi,a(t,y)\xi\rangle\ge\lambda |\xi|^2
\qquad (t\ge 0,\ y,\xi\in\mathbb R^d).
$$

Give $W_d=C([0,\infty),\mathbb R^d)$ the topology of uniform convergence on compact time intervals. For $(s,x)\in[0,\infty)\times\mathbb R^d$, write $\mathbb P_{s,x}$ for the unique law on $W_d$ solving the Stroock–Varadhan martingale problem for $(b,a)$ from $(s,x)$. The coordinate process equals $x$ on $[0,s]$ almost surely, and the generator acts from time $s$ onward.

The law is weakly continuous jointly in the starting time and point. If $(s_n,x_n)\to(s,x)$, then for every bounded continuous $F:W_d\to\mathbb R$,

$$
\lim_{n\to\infty}\int_{W_d} F\,d\mathbb P_{s_n,x_n}
=\int_{W_d} F\,d\mathbb P_{s,x}.
$$

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Stroock–Varadhan well-posedness and strong Markov property for continuous uniformly elliptic diffusions](stroock-varadhan-well-posedness-elliptic-bounded-drift.md), for existence and uniqueness from every start.

## Proof depends on

- [Uniform occupation control and tightness for moving diffusion starts](uniform-occupation-control-and-tightness-for-moving-diffusion-starts.md), for the error in replacing the Borel drift by continuous fields.
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Finite measures on Polish spaces are inner regular](../../../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for approximation under a fixed finite measure.
- [Monotone class theorem](../../../../MeasureTheory/measurable-spaces/monotone-class-theorem/generate-monotone-class-eq.md), for testing martingale increments against the entire past.

## Sources

The continuity statement is derived here in the setting of the following references.

- D. W. Stroock and S. R. S. Varadhan, [*Multidimensional Diffusion Processes*](https://link.springer.com/book/10.1007/3-540-28999-2), Classics in Mathematics, Springer (2006), Chapter 7, Theorem 7.2.1 (not read; unverified), and Chapter 6, Theorem 6.2.2 (not read; unverified).
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://link.springer.com/book/10.1007/978-1-4612-0949-2), 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), Chapter 5, Section 5.4, Theorem 5.4.28 (not read; unverified).
