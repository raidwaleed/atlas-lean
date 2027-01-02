# Weighted Bergman spaces $A^p_\alpha$ of the unit disc

Let $\mathbb D=\{z\in\mathbb C:|z| < 1\}$ be the [open unit disc](disc.md), let $dA$ be Lebesgue area measure, and let $p>0$ and $\alpha>-1$ be real numbers. Define the measure $A_\alpha$ on the Borel subsets of $\mathbb D$ by

$$
dA_\alpha(z)=\frac{\alpha+1}{\pi}\,(1-|z|^2)^\alpha\,dA(z).
$$

The **weighted Bergman space** $A^p_\alpha$ is the set of all [holomorphic functions](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) $f\colon\mathbb D\to\mathbb C$ with $\|f\|_{p,\alpha} < \infty$, where

$$
\|f\|_{p,\alpha}=\Bigl(\int_{\mathbb D}|f|^p\,dA_\alpha\Bigr)^{1/p}.
$$

For $\alpha=0$ it is written $A^p$.

## Remarks

The measure $A_\alpha$ is a probability measure. If $p\ge 1$, then $\|\cdot\|_{p,\alpha}$ is a norm on the complex vector space $A^p_\alpha$. If $0 < p < 1$, then $(f,g)\mapsto\|f-g\|_{p,\alpha}^p$ is a metric on $A^p_\alpha$.

For $p=2$ and $\alpha=0$, the page [Bergman space $A^2$ of the unit disc](bergman.md) uses $dA$ without the factor $1/\pi$.

These remarks are not part of the definition.

## Expansion

- Source-check: look in the book of Hedenmalm, Korenblum and Zhu for the definition of the weighted Bergman spaces of the disc, compare the range of $p$ and $\alpha$ and the normalisation of the measure with it, and give the place.

## Depends on

- [The open unit disc](disc.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

None.

## Sources

- H. Hedenmalm, B. Korenblum and K. Zhu, *Theory of Bergman Spaces*, Graduate Texts in Mathematics 199, Springer, 2000 (not read; unverified).
