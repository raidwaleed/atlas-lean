# Support inequality for the Fourier transform on a locally compact abelian group

Let $G$ be a locally compact Hausdorff abelian group with a [regular](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $m$ on its Borel sets, and let $\widehat G$ be its [Pontryagin dual](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md), with the compact-open topology. For $f \in L^1(G)$ put

$$\widehat f(\chi) = \int_G f(x)\,\overline{\chi(x)}\,dm(x) \qquad (\chi \in \widehat G).$$

Let $\widehat m$ be a regular Haar measure on $\widehat G$ that is normalised for the Plancherel theorem, that is,

$$\int_{\widehat G} |\widehat f|^2\,d\widehat m = \int_G |f|^2\,dm \qquad \text{for every } f \in L^1(G) \cap L^2(G).$$

Since $L^1(G) \cap L^2(G)$ is dense in $L^2(G)$, the map $f \mapsto \widehat f$ on $L^1(G) \cap L^2(G)$ extends uniquely to a linear isometry $\mathcal F : L^2(G) \to L^2(\widehat G)$.

Let $f \in L^2(G)$ be nonzero, and put $A = \{x \in G : f(x) \ne 0\}$ and $B = \{\chi \in \widehat G : \mathcal F f(\chi) \ne 0\}$; these sets are determined up to sets of measure $0$. Then

$$m(A)\,\widehat m(B) \ge 1,$$

where the product is $\infty$ if one of the two measures is infinite.

## Remarks

The Plancherel theorem for $G$ and $m$ states that there is exactly one regular Haar measure $\widehat m$ with this normalisation.

For a finite group $G$ with the counting measure $m$, the measure $\widehat m$ gives the mass $1/|G|$ to each character. See [Donoho–Stark uncertainty principle](../../discrete-fourier-analysis/donoho-stark-uncertainty-principle/card-le-mul-card-filter-support.md) for this case.

These remarks are not part of the statement.

## Expansion

Both measures are positive: $m(A) > 0$ since $f \ne 0$, and $\widehat m(B) > 0$ since $\|\mathcal F f\|_2 = \|f\|_2 > 0$. If one of them is infinite, there is nothing more to prove. Suppose that both are finite. By the Cauchy–Schwarz inequality

$$\int_G |f|\,dm = \int_A |f|\,dm \le m(A)^{1/2}\,\|f\|_2 < \infty,$$

so $f \in L^1(G) \cap L^2(G)$ and $\mathcal F f = \widehat f$ almost everywhere. For every $\chi \in \widehat G$ we have $|\widehat f(\chi)| \le \int_G |f|\,dm$. Hence

$$\|f\|_2^2 = \int_B |\widehat f|^2\,d\widehat m \le \widehat m(B)\,\Big(\int_G |f|\,dm\Big)^2 \le \widehat m(B)\,m(A)\,\|f\|_2^2.$$

Divide by $\|f\|_2^2$, which is positive and finite. This is a proof, and it is not part of the statement.

- Source-check: look in the survey of Folland and Sitaram for this inequality, compare the statement with it and give the place.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Simple functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md), for the density of $L^1(G) \cap L^2(G)$ in $L^2(G)$
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for the Cauchy–Schwarz inequality
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Unique bounded extension of a bounded linear map from a dense subspace](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md)

## Sources

- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997) (not read; unverified).
