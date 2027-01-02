# Strict dominance of the real Lotka root for a density

Let $\varphi\ge 0$ be a measurable net maternity density on $[0,\infty)$, not almost everywhere zero, with [all exponential moments finite](net-maternity-exponential-moments.md). For $z\in\mathbb C$ put

$$
F(z)=\int_0^\infty e^{-za}\varphi(a)\,da.
$$

If $r\in\mathbb R$ satisfies $F(r)=1$, then every nonreal solution $z$ of $F(z)=1$ satisfies $\operatorname{Re}z<r$. No upper bound on reproductive age is assumed.

## Proof sketch

The function $F$ is the [Lotka transform at a complex argument](../../matrix-population-models/char-fun-complex.md). Its integral converges absolutely, since [$|e^{-za}|=e^{-a\operatorname{Re}z}$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md).

Let $F(z)=1$ with $z=x+iy$ and $y\ne0$. The real parts give

$$
1=\int_0^\infty e^{-xa}\cos(ya)\,\varphi(a)\,da.
$$

Here $\cos(ya)<1$ except for the countably many $a$ in $(2\pi/y)\mathbb Z$, which form a [set of measure zero](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/countable-null.md). So the nonnegative function $e^{-xa}(1-\cos(ya))\varphi(a)$ is not almost everywhere zero, and [its integral is positive](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md). Hence $F(x)>1=F(r)$. On the real line $F$ is [strictly decreasing](lotka-transform-on-the-real-line.md), so $x<r$.

## Related topics

- [Failure of strict dominance for periodic fertility in discrete time](periodic-fertility-and-lotka-roots.md)

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicEquation.lean`, `charFunComplex`, for the complex transform (conventions only).
- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `IsNetMaternity.integrable_exp`, for the moment condition (conventions only). Strict dominance without a last reproductive age is derived here.
