# Square-root bounds for the inverse hyperbolic cosine at one

For real $x>0$ put $u=\operatorname{arcosh}(1+x)$, where $\operatorname{arcosh} y=\log(y+\sqrt{y^2-1})$ for $y\ge1$. Then

$$
\frac{\sqrt{2+x}}{1+x}\le \frac{u}{\sqrt{x}}\le\sqrt{2+x}.
$$

In particular,

$$
\lim_{x\downarrow0}\frac{\operatorname{arcosh}(1+x)}{\sqrt{x}}=\sqrt{2}.
$$

See [Real logarithm](../exponentials-logarithms-and-powers/real-logarithm/log.md) and [Real square root](../exponentials-logarithms-and-powers/real-square-root/sqrt.md) for the two functions in the formula for $\operatorname{arcosh}$.

## Proof sketch

For $x>0$ one has $u>0$, $\cosh u=1+x$ and $\sinh u=\sqrt{x(2+x)}$, by [Hyperbolic sine of the inverse hyperbolic cosine](hyperbolic-sine-of-the-inverse-hyperbolic-cosine.md). By [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), $\sinh u=u\cosh\xi$ for some $\xi\in(0,u)$, and $1\le\cosh\xi\le\cosh u=1+x$. Hence $u/\sqrt x=\sqrt{2+x}/\cosh\xi$ lies between the two bounds. Both bounds tend to $\sqrt2$ as $x\downarrow0$.

For real $s$ the functions $\sinh s=(e^s-e^{-s})/2$ and $\cosh s=(e^s+e^{-s})/2$ are each the derivative of the other. The logarithm is increasing on positive arguments and inverts the exponential there. The nonnegative square root is continuous and multiplicative on nonnegative reals. A function trapped between two functions with the same right limit has that limit.

## Sources

- Mathlib, `Real.arcosh` and `Real.sinh_arcosh`, for the convention and the hyperbolic sine identity. The inequalities follow by the mean value theorem.
