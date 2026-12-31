# The spectral measure of a real multiplication operator

Let $(Y,\Sigma,\mu)$ be a measure space and $\varphi:Y\to\mathbb R$ a [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) function. Let $M_\varphi$ be multiplication by $\varphi$ on complex [$L^2(\mu)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with its maximal domain $D(M_\varphi)=\{f\in L^2(\mu):\varphi f\in L^2(\mu)\}$. For a Borel set $B\subseteq\mathbb R$ let $P(B)$ be multiplication by the indicator of $\varphi^{-1}(B)$. The inner product $\langle f,g\rangle=\int\bar fg\,d\mu$ is linear in the second variable, as on the page on projection-valued measures.

1. $P$ is a [projection-valued measure](projection-valued-measures.md) on the Borel sets of $\mathbb R$. For $f,g\in L^2(\mu)$ the complex measure $B\mapsto\langle f,P(B)g\rangle$ is the image under $\varphi$ of the measure $\bar fg\,d\mu$.
2. For every bounded Borel function $h$ on $\mathbb R$, the [spectral integral](spectral-integration-against-a-pvm.md) $h(P)$ is multiplication by $h\circ\varphi$.
3. $M_\varphi$ is self-adjoint, it equals the spectral integral of the identity function against $P$ with its maximal domain, and so $P$ is its spectral measure. In particular $\mathbf 1_B(M_\varphi)$ is multiplication by the indicator of $\varphi^{-1}(B)$ for every Borel set $B$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Projection-valued measures on a Hilbert space](projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](spectral-integration-against-a-pvm.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](unbounded-self-adjoint-and-trace-class-operators.md), for the uniqueness of the spectral resolution
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md), applied to squared errors dominated by $|f|^2$ and, on the maximal domain, by $|\varphi g|^2$

## Expansion

Find a place in a textbook for the statement, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
