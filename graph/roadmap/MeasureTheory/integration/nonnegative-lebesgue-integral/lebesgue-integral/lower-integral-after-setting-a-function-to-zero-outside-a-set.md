# Lower integral after setting a function to zero outside a set

Let $\mu$ be a measure on a measurable space $X$ and let $B\subseteq X$
be measurable. For any $f:X\to[0,\infty]$, write $f_B$ for the function
equal to $f$ on $B$ and zero elsewhere. Then the
[lower Lebesgue integral](lintegral.md) satisfies

$$
\int_X f_B\,d\mu=\int_X f\,d(\mu|_B),
$$

where $\mu|_B$ is the [restriction of the measure to the set](../../../measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md).
No measurability of $f$ or finiteness of the integral is required.

## Sources

- Mathlib, [`MeasureTheory.lintegral_indicator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean#L509-L515).
