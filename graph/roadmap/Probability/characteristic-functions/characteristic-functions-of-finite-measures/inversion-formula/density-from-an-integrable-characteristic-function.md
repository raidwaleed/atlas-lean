# A finite measure with integrable characteristic function has a continuous density

Let $\mu$ be a finite Borel measure on $\mathbb R^n$ whose [characteristic function](../characteristic-function/char-fun.md) $\varphi(\xi)=\int e^{i\langle x,\xi\rangle}\,\mu(dx)$ is integrable for Lebesgue measure. Put

$$
p(y)=(2\pi)^{-n}\int_{\mathbb R^n}e^{-i\langle\xi,y\rangle}\varphi(\xi)\,d\xi\qquad(y\in\mathbb R^n).
$$

Then $p$ is real, continuous, bounded, nonnegative and integrable, and $\mu(A)=\int_Ap(y)\,dy$ for every Borel set $A\subseteq\mathbb R^n$.

## Depends on

- [Characteristic function of a measure](../characteristic-function/char-fun.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $\varphi$ is continuous, the integrand $e^{i\langle x,\xi\rangle}$ being bounded by $1$, which is integrable for the finite $\mu$ (Mathlib, `MeasureTheory.continuous_charFun`); and $p$ is continuous, its integrand being dominated by the integrable $|\varphi|$, with $|p|\le(2\pi)^{-n}\int|\varphi|$.
- $\varphi(-\xi)=\overline{\varphi(\xi)}$ (Mathlib, `MeasureTheory.charFun_neg`), so the substitution $\xi\mapsto-\xi$ shows $\overline{p(y)}=p(y)$.
- [Fourier inversion formula](../../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md), with the transform $\mathcal Fg(w)=\int e^{-2\pi i\langle v,w\rangle}g(v)\,dv$: for a smooth compactly supported real $f$, which is a Schwartz function (Mathlib, `HasCompactSupport.toSchwartzMap`), $\mathcal Ff$ is a Schwartz function by the [Fourier transform on the Schwartz space](../../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md), hence integrable (Mathlib, `SchwartzMap.integrable`), and $f=\mathcal F^{-1}\mathcal Ff$; and, as $p(y)=(2\pi)^{-n}\mathcal F\varphi(y/2\pi)$, inversion for the continuous integrable $\varphi$ once $p$ is integrable gives $\int e^{i\langle y,t\rangle}p(y)\,dy=\mathcal F^{-1}\mathcal F\varphi(t)=\varphi(t)$.
- Dilations of Lebesgue measure: $\int g(y/2\pi)\,dy=(2\pi)^n\int g$, and $y\mapsto g(y/2\pi)$ is integrable exactly when $g$ is (Mathlib, `MeasureTheory.Measure.integral_comp_smul`, `MeasureTheory.integrable_comp_smul_iff`); used to pass between $p$ and $\mathcal F\varphi$ and between $\mathcal Ff(\xi/2\pi)$ and $\mathcal Ff$ in the Fubini steps and in the inversion.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): $\int fp\,dy=(2\pi)^{-n}\int\varphi(\xi)\mathcal Ff(\xi/2\pi)\,d\xi=\int\mathcal F^{-1}\mathcal Ff\,d\mu=\int f\,d\mu$, the integrands $|f(y)\varphi(\xi)|$ and $|\mathcal Ff(\xi/2\pi)|$ being integrable for Lebesgue measure times Lebesgue measure and for Lebesgue measure times the finite $\mu$.
- [A smooth compactly supported cutoff](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md): if $p(y_0)<0$, then $p<0$ on an open ball $B$ about $y_0$ by continuity, and the cutoff gives a smooth $f\ge0$ with support in $B$ and $f(y_0)=1$. Then $fp\le0$ everywhere and, by continuity, $fp\le f(y_0)p(y_0)/2<0$ on a smaller ball, which has positive Lebesgue measure, so $\int fp\,dy<0$; but $\int fp\,dy=\int f\,d\mu\ge0$, a contradiction. So $p\ge0$.
- Smooth bumps equal to $1$ on a ball (Mathlib, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.nonneg`, `ContDiffBump.le_one`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.contDiff`): for each radius $R$ some such $f$ has $\mathbf 1_{B_R}\le f\le1$, so $\int_{B_R}p\le\int fp=\int f\,d\mu\le\mu(\mathbb R^n)$, and $p$ is integrable by the [monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) applied to $p\,\mathbf 1_{B_R}$ on the increasing balls $B_R$, $R=1,2,\ldots$
- Finite measures with a density (Mathlib, `MeasureTheory.isFiniteMeasure_withDensity_ofReal`, `integral_withDensity_eq_integral_smul`, `MeasureTheory.withDensity_apply`): $\nu=p(y)\,dy$ is a finite measure, $\int g\,d\nu=\int p\,g\,dy$, so its characteristic function is $\int e^{i\langle y,t\rangle}p(y)\,dy=\varphi(t)$, and $\nu(A)=\int_Ap(y)\,dy$.
- [Characteristic functions determine finite measures](char-fun-determines-finite-measures.md): the finite measure $p(y)\,dy$ has characteristic function $\varphi$, so it equals $\mu$.

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
