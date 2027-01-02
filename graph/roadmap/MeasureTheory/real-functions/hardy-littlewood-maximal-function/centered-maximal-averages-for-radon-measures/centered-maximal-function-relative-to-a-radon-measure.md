# Centered maximal function relative to a Radon measure

Let $n\ge0$ be an integer, let $\mu$ be a measure on the Borel sets of $\mathbb R^n$, and let $f:\mathbb R^n\to\mathbb R$ be any function. Write $C(x,r)=\{y\in\mathbb R^n:\lVert y-x\rVert\le r\}$ for the closed Euclidean ball. The centered maximal function of $f$ relative to $\mu$ has at every $x\in\mathbb R^n$ the value

$$
 M_\mu f(x)=\sup_{r>0}\frac{1}{\mu(C(x,r))}\int_{C(x,r)}|f(y)|\,d\mu(y)
$$

in $[0,\infty]$, where $r$ runs through all positive real numbers. The supremum may be infinite. Two conventions give every average a finite value: the integral is read as $0$ when $|f|$ is not $\mu$-integrable over $C(x,r)$, and the average is read as $0$ when $\mu(C(x,r))$ is $0$ or $\infty$.

See [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md), [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) and [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the notions used here.

## Remarks

The source's claims beyond the statement above. The source takes $n\ge1$, a positive [Radon measure](../../../measures/regular-measures/radon-measures/regular.md) $\mu$ on $\mathbb R^n$, a real $\mu$-[measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f$ that is integrable in absolute value on compact sets, and points $x$ of the support $S$ of $\mu$, that is, points $x$ for which every [open ball](../../../../Topology/metric-spaces/metric-open-ball.md) about $x$ has positive $\mu$-measure. Then $0<\mu(C(x,r))<\infty$ and the integral of $|f|$ over $C(x,r)$ is finite for every $r>0$, so neither convention is used. The measure in the denominator is the same one used in the integral. These remarks are not part of the formal statement.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.5, display introducing the centered maximal function before Theorem 4.36, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114); [§4.1, Definition 4.1, p. 86](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=89) (Radon outer measure), [Theorem 4.2, p. 87](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90) and [§4.2, proof of Lemma 4.16, p. 98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101) (closed balls).
