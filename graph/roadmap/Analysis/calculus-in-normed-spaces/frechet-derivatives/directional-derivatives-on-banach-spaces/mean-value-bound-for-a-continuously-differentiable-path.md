# Mean-value bound for a continuously differentiable Banach-valued path

Let $a\le b$ be real numbers, let $Y$ be a real normed space, and let $g\colon\mathbb R\to Y$ be continuously differentiable on the closed interval $[a,b]$, with one-sided derivatives at the endpoints; for $a=b$ this is no condition. Then

$$\|g(b)-g(a)\|\le (b-a)\sup_{a\le t\le b}\|g'(t)\|.$$

In the supremum, $g'(t)$ is the ordinary two-sided derivative of $g$ at $t$; at an endpoint where it does not exist, it is taken to be $0$. The space $Y$ need not be complete.

## Remarks

The source's claims beyond the statement above. The source takes a Banach space $Y$ and a path $g$ that is continuously differentiable on an open interval containing $[a,b]$. This is a case of the statement: give $g$ the value $0$ outside that interval. In this case $g'(t)$ exists for every $t\in[a,b]$, and the convention at the endpoints is not used.

## Proof sketch

For $a=b$ both sides are zero. Let $a<b$, and let $M$ be the supremum. It is finite: on the open interval $g'$ agrees with the derivative within $[a,b]$, which is continuous on a compact interval, and the endpoints add at most two values. The derivative within $[a,b]$ has norm at most $M$ on the open interval, hence by continuity also at the endpoints. The mean value inequality now bounds $\|g(b)-g(a)\|$ by $M(b-a)$.

In the case of the remark there is another argument, which uses that $Y$ is complete. By the [integral of a derivative](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), $g(b)-g(a)=\int_a^b g'(t)\,dt$. The continuous function $t\mapsto\|g'(t)\|$ has a finite maximum $M$ on $[a,b]$ by the [extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md). The [norm of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md) is at most $\int_a^b\|g'(t)\|\,dt\le(b-a)M$.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001, Chapter 13, §13.2, Theorem 13.4 and its proof on printed p. 385, using (13.12)–(13.13), pp. 383–384.
- [Pinned Mathlib interval mean-value bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L326 "norm_image_sub_le_of_norm_deriv_le_segment'"): the derivative need only exist within the interval and satisfy a finite bound; continuous differentiability and completeness of the target are not required.
