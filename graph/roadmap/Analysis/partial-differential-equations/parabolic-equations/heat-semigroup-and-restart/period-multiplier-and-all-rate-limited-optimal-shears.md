# Period multiplier and all rate limited optimal shears

Fix $T,S,\kappa>0$ and $R\ge0$. Let $F:[0,T]\to\mathbb R$ be Lipschitz with
$F(0)=F(T)=0$, $|F'|\le S$ almost everywhere and $\max F-\min F\le R$.
Extend $F$ periodically. On $X=(\mathbb R/2\pi\mathbb Z)_x\times\mathbb R_y$
with measure $dx\,dy$, consider

$$
u_t+F'(t)y u_x=\kappa\Delta u,\qquad \Delta=\partial_x^2+\partial_y^2.
$$

For every $\tau>0$ and $f\in L^2(X)$ there is exactly one weak solution
$u\in C([0,\tau];L^2(X))$ with $u(0)=f$. Here the weak equation is

$$
\int_0^\tau\!\int_X u\bigl(\varphi_t+F'(t)y\varphi_x+\kappa\Delta\varphi\bigr)\,dx\,dy\,dt=0
$$

for every smooth compactly supported test function $\varphi$ on $(0,\tau)\times X$.
Use the Fourier transform

$$
\widehat f(k,\eta)=\int_0^{2\pi}\!\int_{\mathbb R}e^{-ikx-i\eta y}f(x,y)\,dy\,dx,
\qquad k\in\mathbb Z,\quad \eta\in\mathbb R,
$$

with the integral in $y$ understood in $L^2$. For $0\le t\le\tau$ the solution satisfies

$$
\widehat u(t,k,\eta-kF(t))=
\exp\!\left(-\kappa\int_0^t\bigl[k^2+(\eta-kF(s))^2\bigr]\,ds\right)\widehat f(k,\eta).
$$

Let $\mu$ be the image of Lebesgue measure on $[0,T]$ under $F$, of mass $T$. Put

$$
m=\frac1T\int z\,d\mu(z),\qquad v=\frac1T\int(z-m)^2\,d\mu(z).
$$

The period operator $P_F:f\mapsto u(T)$ is the Fourier multiplier

$$
\widehat{P_F f}(k,\eta)=
\exp\!\left(-\kappa T\bigl[(\eta-km)^2+k^2(1+v)\bigr]\right)\widehat f(k,\eta).
$$

The pairs $(m,v)$ from the attainable occupation measures parametrize all such operators:
two cycles give the same operator exactly when both moments agree. For each integer $N\ge1$,
the map $f\mapsto u(NT)$ is $P_F^N$, with the multiplier raised to the $N$th power.

On the subspace of data with zero circle mean for almost every $y$, the norm of $P_F^N$
is $\exp(-N\kappa T(1+v))$. No nonzero datum in this subspace attains this norm.

Write $a=\min F$, $b=\max F$, $w=b-a$, $d=(a+b)/2$ and
$\nu=\mu-\frac{2}{S}\mathbf 1_{[a,b]}(z)\,dz$. The variance deficit at fixed excursion is

$$
\frac{w^2}{4}-\frac{w^3}{3ST}-v
=(m-d)^2+\frac1T\int(z-a)(b-z)\,d\nu(z).
$$

For $w>0$ it vanishes exactly when $\nu$ consists of equal masses at $a$ and $b$,
allowing both masses to be zero. The minimum operator norm over strains is

$$
\exp(-N\kappa T(1+v_*)),\qquad
v_*=\frac{r^2}{4}-\frac{r^3}{3ST},\qquad r=\min(R,ST/2).
$$

For $r>0$ the minimizers are exactly the cycles of excursion $r$ with one linear ascent
of slope $S$, one linear descent of slope $-S$ and a dwell of length $(T-2r/S)/2$
at each extreme on the time circle. The vertical placement and time origin are free
subject to $F(0)=0$. At $r=ST/2$ the cycle is triangular with no dwell. At $R=0$ only
the zero strain is admissible.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Variance of a real random variable](../../../../Probability/moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Exact occupation measures of closed shear strains](exact-occupation-measures-of-closed-shear-strains.md)
- [Optimal finite-time diffusion under a linear shear](../weak-solutions-of-parabolic-equations/diffusive-energy/optimal-finite-time-diffusion-under-a-linear-shear.md): the fixed-shear norm and nonattainment, not the optimization under an integral rate budget.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Local smooth approximation of Sobolev functions by mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Separate weak evolution in sheared coordinates and restart at zero strain from identification of the two moments. For the optimization, isolate the variance deficit at fixed excursion and the equality conditions for both crossing times.

## Sources

The period multiplier and the classification of optimal cycles are derived here. The reference is for the complex Fourier series convention on the circle only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162 (not read; unverified).
