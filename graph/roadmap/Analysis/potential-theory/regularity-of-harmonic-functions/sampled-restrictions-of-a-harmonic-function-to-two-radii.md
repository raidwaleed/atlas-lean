# Sampled restrictions of a harmonic function to two radii

Let $u$ be a real harmonic function on $|z| < R$, where $R>0$, and fix $0 < \alpha\le\pi$. Let $(r_k)$ and $(s_k)$ be sequences in $(0,R)$ tending to zero, each with distinct terms. The two sequences may differ. The values $u(r_k)$ and $u(s_ke^{i\alpha})$ at these known radii uniquely determine the Taylor series at zero of $t\mapsto u(t)$ and $t\mapsto u(te^{i\alpha})$, respectively.

For $n\ge1$ let $a_n$ and $b_n$ be the coefficients of $t^n$ in the Taylor series at zero of $t\mapsto u(t)$ and of $t\mapsto u(te^{i\pi/(2n)})$, respectively. Then, for $0\le r < R$ and every real $\theta$,

$$
u(re^{i\theta})=u(0)+\sum_{n\ge1} r^n\bigl(a_n\cos(n\theta)+b_n\sin(n\theta)\bigr).
$$

If $d_n$ and $e_n$ are the coefficients of $t^n$ in the Taylor series at zero of $t\mapsto u(t)$ and $t\mapsto u(te^{i\alpha})$, respectively, then $d_0=e_0=u(0)$ and, for $n\ge1$,

$$
d_n=a_n,\qquad e_n=a_n\cos(n\alpha)+b_n\sin(n\alpha).
$$

See [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md) for harmonic functions.

## Proof sketch

By [Harmonic functions on simply connected domains are real parts](../exists-differentiable-on-re-eq-of-harmon.md), $u=\operatorname{Re}F$ on the disk for a holomorphic function $F$. For $0 < \rho < R$, [The Taylor series of a holomorphic map converges to it](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md) gives the local Taylor expansion of $F$ on $|z| < \rho/\mathrm e$. The Taylor series $\sum_{n\ge0}c_nz^n$ of $F$ at zero represents $F$ on the whole disk by [Taylor series of a holomorphic function on an open disc](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md), and its real part is the expansion of $u$, with $a_n=\operatorname{Re}c_n$ and $b_n=-\operatorname{Im}c_n$ for $n\ge1$. The homogeneous Taylor terms of $u$ at zero restrict to the Taylor terms on each line through zero. If the restrictions of two harmonic functions to one of the two lines agree at the sampled radii, then the difference of the restrictions is real-analytic by [Harmonic functions are real-analytic](harmonic-functions-are-real-analytic.md), and its zeros accumulate at zero. By [The local zero alternative](../../calculus-in-normed-spaces/analytic-maps/isolated-zeros-of-analytic-maps/the-local-zero-alternative.md) the two restrictions have the same Taylor series there.

## Sources

The determination of the two series from samples and the coefficient formulas are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.1, (6.4.6)–(6.4.10), printed p. 227 (not read; unverified): the angular modes $\cos(n\theta)$ and $\sin(n\theta)$ only.
