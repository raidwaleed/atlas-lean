# Derivatives of a Sobolev-smooth path are bounded and jointly continuous

Let $v\colon\mathbb R^3\times I\to\mathbb R^k$ be a [Sobolev-smooth path](sobolev-smooth-path.md) on an interval $I\subseteq\mathbb R$, and let $m\ge0$. For every $t\in I$ the derivative $D_x^mv(\cdot,t)$ is bounded on $\mathbb R^3$, and

$$
\sup_{x\in\mathbb R^3}|D_x^mv(x,s)-D_x^mv(x,t)|\longrightarrow0\qquad\text{as }s\to t\text{ in }I.
$$

In particular $\sup_x|D_x^mv(x,t)|$ is a continuous function of $t\in I$, and $D_x^mv$ is continuous on $\mathbb R^3\times I$.

As in the definition, $D_x^mv(x,t)$ is an $m$-linear map and $|\cdot|$ is its operator norm.

## Depends on

- [Paths of functions with square integrable derivatives of all orders](sobolev-smooth-path.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md), for $n=3$, $s=2$ and $k=0$
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/weighted-fourier-realization.md), for the norm of $H^2(\mathbb R^3)$
- [Fourier differentiation identity for $L^2$ weak derivatives](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-differentiation-for-weak-derivatives.md), for derivatives through order two
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Moving a line derivative across a bilinear pairing](../../calculus-in-normed-spaces/integration-by-parts-for-directional-derivatives/moving-a-line-derivative-across-a-bilinear-pairi.md), for classical derivatives as weak derivatives
- [Continuous functions equal almost everywhere for a measure of full support](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md)

## Expansion

- Establish the statement in Lean or locate a settling source for it.

## Related topics

- [Supremum estimate on the low-dimensional Laplacian domain](../../operator-theory/compact-and-fredholm/compact-operators/potential-criteria-for-the-free-laplacian/supremum-estimate-on-the-low-dimensional-laplacian-domain.md): a bound of the same kind for the elements of $H^2(\mathbb R^3)$, by the $L^2$ norms of the function and of its Laplacian

## Sources

- The statement and its proof are derived here.
