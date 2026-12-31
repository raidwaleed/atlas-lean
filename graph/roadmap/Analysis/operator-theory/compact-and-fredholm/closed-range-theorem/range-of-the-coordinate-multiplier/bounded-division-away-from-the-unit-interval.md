# Bounded division away from the unit interval

Let $M$ be multiplication by $x$ on complex $L^2([0,1],dx)$. For $\lambda\in\mathbb C\setminus[0,1]$, multiplication by $x-\lambda$ is bijective and its inverse acts on every datum $g$ by

$$
((M-\lambda I)^{-1}g)(x)=\frac{g(x)}{x-\lambda}\quad\text{almost everywhere}.
$$

The denominator stays bounded away from zero on the whole interval, so the inverse is a bounded operator on the same $L^2$ space.

## Proof sketch

The continuous distance to $\lambda$ has a [positive minimum](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md) on $[0,1]$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), World Scientific, §9.2, Example 9.5, p. 219, division for parameters outside the closed unit interval; compare the opposite sign in the resolvent convention (9.4).

## Related topics

- [Spectrum of a multiplication operator on L²](../../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm.md)
