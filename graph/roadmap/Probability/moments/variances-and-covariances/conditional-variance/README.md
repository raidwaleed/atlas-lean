# Conditional variance

For a real function $X$ on a space with measure $μ$, write $m$ for its conditional mean given a σ-algebra $𝓖$. The conditional variance is the conditional mean of $(X-m)^2$ given $𝓖$. If $X$ is not integrable, Mathlib sets the inner mean $m$ to zero; this does not by itself make the outer mean zero. For example, on the natural numbers with counting measure and the full σ-algebra, $X(n)=1/(n+1)$ is square-integrable but not integrable. Its conditional variance is $X^2$ almost everywhere, because $X^2$ is integrable and already measurable for the full σ-algebra. The outer mean defaults to zero if $𝓖$ is not contained in the ambient σ-algebra, if the measure trimmed to $𝓖$ is not σ-finite, or if the squared residual $(X-m)^2$ is not integrable. The last condition is not the same as $X-m$ lying outside $L^2$, because membership in $L^2$ also requires measurability. For instance, on $[0,1]$ with Lebesgue measure, let $X$ be $1$ on a set that is not Lebesgue measurable and $-1$ elsewhere. Then $X$ is not integrable, so $m=0$, and $X-m$ is not in $L^2$. But $(X-m)^2=1$ is integrable, so the conditional variance is $1$, not zero, whenever $𝓖$ is contained in the ambient σ-algebra.

## Idea

The subtraction removes the mean already predicted by the available information. Squaring measures the size of the remaining fluctuation without cancellation between signs.

## Statements

- [A conditional mean of a squared residual](a-conditional-mean-of-a-squared-residual.md) (`ProbabilityTheory.condVar`)
