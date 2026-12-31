# Integrating the real projection of a nonnegative function

Let $\mu$ be a measure on a measurable space $X$. Suppose
$f:X\to[0,+\infty]$ agrees $\mu$-almost everywhere with a measurable
function and is finite $\mu$-almost everywhere. Write $R$ for the
[real projection](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/extended-nonnegative-real-projection.md),
which fixes finite values and takes $+\infty$ to zero. Then

$$
\int_X R(f(x))\,d\mu(x)=R\!\left(\int_X f(x)\,d\mu(x)\right).
$$

The left side is the [Bochner integral](integral.md), taken to be zero
for a nonintegrable function. The integral inside $R$ is the
[lower Lebesgue integral](lintegral.md) and need not be finite.

## Sources

- The mathlib Community, *mathlib4*, [`MeasureTheory.integral_toReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L755-L759).
