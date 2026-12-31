# Centered maximal average of an inverse radial power

Let $n\ge1$ and $0<\alpha<n$. On $\mathbb R^n\setminus\{0\}$ put $f(y)=|y|^{-\alpha}$; its value at the single missing point does not affect any ball integral. For $x\in\mathbb R^n$, let $B(x,r)$ be the open Euclidean ball with center $x$ and radius $r>0$. With $|B|$ denoting Lebesgue volume, the centered maximal function is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

There is a finite positive constant $C(n,\alpha)$, independent of $x$, such that

$$
Mf(x)=C(n,\alpha)|x|^{-\alpha}\qquad (x\ne0).
$$

## Proof sketch

Lebesgue measure in dimension $n\ge1$ is [atomless](../../../measures/atomless-measures/null-singleton-class.md), so one may set $f(0)=0$ throughout the calculation without changing any ball integral.

Write $x=tz$ with $t=|x|>0$ and $|z|=1$. The [substitution](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md) $y=tw$ gives a factor $t^n$ in both the integral and the volume of the ball, leaving $t^{-\alpha}$ in the average. The new radius $r/t$ ranges over all positive radii. An orthogonal map taking one unit vector to another preserves the norms and the balls and has absolute determinant one. Thus the maximal value at a unit center is independent of its direction; reflection also covers $n=1$.

Use [monotonicity of the integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): at a unit center $z$, if $r<1/2$, then $|y|>1/2$ on $B(z,r)$. For $r\ge1/2$, integrate the nonnegative function over the larger ball $B(0,r+1)$ but divide first by the original volume. The ratio of the two volumes is bounded by a constant depending only on $n$.

Radial integration on $B(0,R)$ reduces the numerator to a dimensional factor times $\int_0^R \rho^{n-1-\alpha}\,d\rho$. Since $n-1-\alpha>-1$, the integrand is integrable at zero, and $\rho^{n-\alpha}/(n-\alpha)$ is a [primitive](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) on $(0,R)$ continuous at zero. The origin-centered average is therefore a constant depending on $n,\alpha$ times $R^{-\alpha}$, bounded for $R=r+1$ in the large-radius case. This proves finiteness, not optimality, of the unit-center supremum. Positivity follows from any small positive-radius ball there.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.2, Example 2.8, p. 38](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=41); [Lemma 2.7(3), (5), pp. 37–38, stated homogeneity and dilation rules (proof assigned)](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=40).
- Proof inputs at the Mathlib pin: [reflection carries one of two equal-norm vectors to the other](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean#L156-L158), [radial integration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L297-L299) applied to the profile cut off at the ball radius, [integrability of the inverse power below the dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean#L109-L113), and [one-dimensional power integration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L147-L149).
