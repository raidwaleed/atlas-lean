# Hayman auxiliary functions of a product

Let $G$ and $H$ be entire functions that take positive real values at every sufficiently large positive radius, and put $K=GH$. Write $a_G,b_G$, $a_H,b_H$, and $a_K,b_K$ for their Hayman auxiliary functions. Then, for every sufficiently large positive $r$,

$$
a_K(r)=a_G(r)+a_H(r),
\qquad
b_K(r)=b_G(r)+b_H(r).
$$

Consequently, if all four functions $a_G,b_G,a_H,b_H$ tend to $+\infty$ as $r\to+\infty$, then $a_K$ and $b_K$ also tend to $+\infty$.

## Remarks

Here $a$ is the first, [logarithmic-derivative auxiliary function](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-a.md), and $b$ is [$r$ times the derivative](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-b.md) of the first auxiliary function.

## Proof sketch

The first identity follows from the [logarithmic derivative of a product](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md) at $z=r$: multiply by $r$ and take real parts.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, equations (47)–(48), p. 564](https://ac.cs.princeton.edu/home/AC.pdf).
