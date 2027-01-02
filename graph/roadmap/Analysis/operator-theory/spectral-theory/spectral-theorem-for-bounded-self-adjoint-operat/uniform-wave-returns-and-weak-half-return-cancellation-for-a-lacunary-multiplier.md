# Uniform wave returns and weak half-return cancellation for a lacunary multiplier

On $H=L^2((0,1),dx;\mathbb C)$ let $A$ multiply by
$a(x)=\sum_{j\ge 1}d_j(x)/b_j$, where $b_j=2^{2^j}$ and $d_j(x)$ is
the $j$th binary digit of $x$ after the point, using the terminating
expansion at dyadic rationals. Write $U(t)=e^{-itA}$ for $t\in\mathbb R$
and set $t_n=2\pi b_n$ for $n\ge 1$.

The full returns are uniform on the entire unit ball:

$$
\|U(t_n)-I\|=\sup_{\|f\|\le 1}\|U(t_n)f-f\|\le\frac{2\pi}{b_n-1}.
$$

In contrast, $U(t_n/2)$ tends to zero in the weak operator topology:
for all $f,g\in H$,

$$
\langle g,U(t_n/2)f\rangle\longrightarrow 0.
$$

No nonzero $f$ has a relatively compact forward orbit
$\{U(t)f:t\ge 0\}$ in the norm topology. For every nonzero $f$ the
singular continuous scalar spectral measure $\mu_f$ satisfies

$$
\widehat\mu_f(t_n)=\int_{\mathbb R}e^{-it_n\lambda}\,d\mu_f(\lambda)
\longrightarrow \|f\|^2>0.
$$

In particular its Fourier transform does not tend to zero at infinity.

## Depends on

- [An injective binary multiplier supported spectrally on a compact null set](an-injective-binary-multiplier-supported-spectrally-on-a-compact-null-set.md)
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Norm bounds and dense-set tests for strong and weak operator convergence](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/strong-and-weak-limits-of-bounded-operators.md)
- [Fourier transform of a finite complex Borel measure on the line](../../../harmonic-analysis/oscillatory-integrals-and-restriction/fourier-transform-of-a-complex-borel-measure.md)

## Proof depends on

- [Almost everywhere bound for a multiplication operator](../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), for $p=1$.

## Expansion

Compare the phases at full and half times. Isolate the $n$th digit at
half time and test its sign against arbitrary integrable functions.
Separate weak convergence from the norm compactness of an orbit.

## Sources

The return estimate, cancellation and orbit conclusions are derived here.
