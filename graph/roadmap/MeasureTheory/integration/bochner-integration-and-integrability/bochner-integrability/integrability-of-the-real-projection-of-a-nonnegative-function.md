# Integrability of the real projection of a nonnegative function

Let $\mu$ be a measure on a measurable space $X$. Let
$f:X\to[0,+\infty]$ agree $\mu$-almost everywhere with a measurable
function. Write $R$ for the [real projection](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/extended-nonnegative-real-projection.md),
which fixes finite values and sends $+\infty$ to zero.

If the [lower Lebesgue integral](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
of $f$ with respect to $\mu$ is finite, then $R\circ f$ is
[integrable](an-integrable-function.md) with respect to $\mu$.

## Sources

- The mathlib Community, *mathlib4*, [`MeasureTheory.integrable_toReal_of_lintegral_ne_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L950-L952).
