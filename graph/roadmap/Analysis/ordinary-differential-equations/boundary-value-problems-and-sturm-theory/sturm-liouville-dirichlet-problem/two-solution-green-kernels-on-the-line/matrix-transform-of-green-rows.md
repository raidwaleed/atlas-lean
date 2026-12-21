# Matrix spectral transforms of a Green row and its quasi-derivative

Let $A$ be a separated self-adjoint realization of $\tau f=r^{-1}(-(pf')'+qf)$ in $H=L^2(I,r\,dx;\mathbb C)$ on $I=(a,b)$. Assume $p,r>0$ almost everywhere and $1/p,q,r$ real and locally integrable. Use the locally absolutely continuous representatives of solutions and their quasi-derivatives $f^{[1]}=pf'$. At a fixed $x_0\in I$, normalize the solutions $c(\lambda,\cdot),s(\lambda,\cdot)$ of $\tau f=\lambda f$ by the respective data $(f,f^{[1]})(x_0)=(1,0),(0,1)$. Write $v=(c,s)^{\mathsf T}$ and $v^{[1]}=(c^{[1]},s^{[1]})^{\mathsf T}$.

Let $d\Omega=R\,d\mu$ be the Weyl matrix measure for this pair, where $\mu=\operatorname{tr}\Omega$ and $R$ is real symmetric, positive semidefinite and of trace one $\mu$-almost everywhere. Use the unitary transform $U:H\to K=L^2(\mathbb R,R\,d\mu)$ with forward kernel $v(\lambda,y)$ against $r(y)\,dy$.

For $z\in\rho(A)$ let $G(z,x,y)$ be the canonical Green kernel of $(A-zI)^{-1}$ relative to $r(y)\,dy$. At each fixed $x\in I$, the row $G(z,x,\cdot)$ and its first-coordinate quasi-derivative $G_x^{[1]}(z,x,\cdot)$ belong to $H$. The latter is taken on the two branches $y<x$ and $y>x$; its value at $y=x$ is immaterial. Both columns on the right below belong to $K$, and in $K$ one has

$$
\bigl(U G(z,x,\cdot)\bigr)(\lambda)=\frac{v(\lambda,x)}{\lambda-z},\qquad
\bigl(U G^{[1]}_x(z,x,\cdot)\bigr)(\lambda)=\frac{v^{[1]}(\lambda,x)}{\lambda-z}.
$$

The fractions are evaluated on the support of $\mu$. Equality in $K$ means that the difference $D$ satisfies $\int_{\mathbb R}D^* R D\,d\mu=0$, not that arbitrary representatives agree componentwise when $R$ has a null direction.

## Depends on

- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Matrix spectral transform for an interior fundamental pair](interior-pair-spectral-transform.md)
- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md)
- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)

## Proof depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): square integrability of the endpoint solutions on the respective sides of $x$.
- [Matrix spectral transform for an interior fundamental pair](interior-pair-spectral-transform.md): unitarity and the real forward kernel.
- [Resolvent pairing on compact spectral data](compact-spectral-resolvent-pairing.md): the two bilinear pairings at fixed $x$.
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md): finite mass on bounded intervals and the matrix-weighted quotient.
- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md): bounds for both numerators on bounded spectral intervals.
- [Support of the interior trace measure](interior-trace-support.md): separation of a real resolvent point from the support.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): boundedness of the pairings on each truncation.
- [Vectors with the same inner product against every vector are equal](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/inner-product-nondegenerate.md): identification in the quotient on each bounded interval, with all tests supported there.
- [Monotone convergence theorem with suprema](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): the nonnegative squared-norm integrands of the columns and their differences from the transformed rows on increasing intervals.

## Expansion

Attach the step from compact tests to both identities in $K$. For each positive integer $N$, show that each proposed column restricted to $[-N,N)$ and extended by zero belongs to $K$ and equals the corresponding truncated transform in the quotient. Specify how the bilinear tests correspond to complex inner products. Include bounds independent of $N$ for the two truncated norms and justify square integrability and equality in the full quotient as $N\to\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=259), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.6, Lemma 9.29, (9.106), p. 247, with (9.97)–(9.101), pp. 245–246, and §9.3, Lemma 9.15, (9.58)–(9.59), p. 236. For the coefficients, realization and kernel see §9.1, (9.1)–(9.3), pp. 217–218, and §9.2, Theorem 9.6 and Lemma 9.7, (9.27)–(9.28), pp. 223–225.
- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=34), Opuscula Math. 33 (2013), 467–563, authors' PDF, (1.4), p. 2, Hypothesis 2.1 and (2.1)–(2.3), p. 5; Theorem 2.7, (2.13), p. 7; Theorem 7.3, (7.13)–(7.16), pp. 22–23; §10, (10.1)–(10.11), Theorem 10.2 and Lemma 10.3, (10.20), pp. 32–34, referring to Lemma 9.6, (9.24)–(9.28), p. 31; Corollary 10.5, (10.27), p. 35. Take their coefficient $s=0$, $p>0$ almost everywhere and angle $\varphi_a=0$.
