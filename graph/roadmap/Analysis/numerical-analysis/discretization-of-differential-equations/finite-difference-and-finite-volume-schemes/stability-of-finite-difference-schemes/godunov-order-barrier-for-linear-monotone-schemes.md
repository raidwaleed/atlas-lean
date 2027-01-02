# Godunov's order barrier for linear monotone schemes

Let $r \ge 0$ be an integer, let $c_{-r}, \dots, c_r$ be real numbers, and let $S$ be the [explicit linear scheme](explicit-linear-scheme-on-the-integer-grid.md) with these coefficients, $(SU)_j = \sum_{m=-r}^{r} c_m U_{j+m}$ for $U : \mathbb{Z} \to \mathbb{R}$ and $j \in \mathbb{Z}$. Let $h \ne 0$ and $\nu$ be real numbers, and suppose that

1. $\sum_{m=-r}^{r} c_m\, q(x + mh) = q(x - \nu h)$ for every real polynomial $q$ of degree at most $2$, the zero polynomial included, and every $x \in \mathbb{R}$;
2. $S$ maps every nondecreasing sequence $\mathbb{Z} \to \mathbb{R}$ to a nondecreasing sequence.

Then $\nu$ is an integer with $|\nu| \le r$, the coefficients are $c_{-\nu} = 1$ and $c_m = 0$ for every other $m$ with $-r \le m \le r$, and $S$ is the exact shift

$$
(SU)_j = U_{j-\nu} \qquad \text{for all } U : \mathbb{Z} \to \mathbb{R} \text{ and } j \in \mathbb{Z}.
$$

See [Godunov's order barrier in terms of moments](godunov-order-barrier-in-terms-of-moments.md) for the form with moment conditions on the coefficients, and [Moment conditions for exactness on quadratic data](moment-conditions-for-exactness-on-quadratic-data.md) for the equivalence of hypothesis 1 and these moment conditions.

## Remarks

- For the advection equation $u_t + a u_x = 0$ with a real constant $a$, a mesh size $h > 0$, a time step $\Delta t > 0$ and the Courant number $\nu = a\,\Delta t/h$, the solution at time $\Delta t$ with initial data $q$ is $q(x - \nu h)$. So hypothesis 1 says that one step of the scheme on any grid $x + h\mathbb{Z}$ reproduces the exact solution for polynomial initial data of degree at most $2$. Here the scheme is called at least second-order accurate in this sense.
- If $\nu$ is not an integer, then no explicit linear scheme satisfies both hypotheses: one that preserves monotonicity is then not second-order accurate in the sense above.
- The theorem says nothing about nonlinear schemes, such as flux- and slope-limited schemes, in which the new values in general do not depend linearly on the old ones.

These remarks are not part of the formal statement.

## Proof sketch

By the equivalence linked above, hypothesis 1 gives the three moment conditions, and the form of the theorem with moment conditions applies.

## Related topics

- [Monotonicity preservation by explicit linear schemes](monotonicity-preservation-by-explicit-linear-schemes.md): hypothesis 2 in terms of the signs of the coefficients.
- [Second-order accuracy and stability of the Lax–Wendroff scheme](lax-wendroff-scheme-for-linear-advection.md): it satisfies hypothesis 1, and one of its coefficients is negative when $\nu$ is not $-1$, $0$ or $1$.
- [Accuracy, stability and monotonicity of the Lax–Friedrichs scheme](lax-friedrichs-scheme-for-linear-advection.md): its coefficients are nonnegative when $|\nu| \le 1$.
- [Upwind scheme](../upwind-scheme/README.md)

## Sources

- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 19, "Nonlinear Stability": the hierarchy monotone, $L^1$-contracting, TVD, monotonicity preserving, and "Theorem (Godunov): A linear, monotonicity preserving method is at most first order accurate", followed by flux and slope limiters. The slide states the theorem informally, without the exception for integer Courant numbers. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec19/>
- Wikipedia, "Godunov's theorem", revision of the article identified by oldid 1386241797: Theorem 1 (the linear scheme $\varphi^{n+1}_j = \sum_m \gamma_m \varphi^n_{j+m}$ is monotonicity preserving if and only if all $\gamma_m \ge 0$) and Theorem 2 (Godunov's order barrier: a linear one-step second-order accurate scheme for the convection equation cannot be monotonicity preserving unless $\sigma = |c|\Delta t/\Delta x$ is a natural number), with proofs testing the scheme on a step and on quadratic data; the article states that it follows P. Wesseling, *Principles of Computational Fluid Dynamics*, Springer, 2001, Section 9.2, "Godunov's order barrier theorem" (pp. 339ff. by the book's table of contents), which was not opened for this page. <https://en.wikipedia.org/w/index.php?title=Godunov%27s_theorem&oldid=1386241797>
