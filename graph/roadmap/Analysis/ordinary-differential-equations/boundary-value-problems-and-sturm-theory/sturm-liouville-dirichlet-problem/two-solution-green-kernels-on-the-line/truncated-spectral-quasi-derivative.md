# Quasi-derivative under a truncated spectral integral

Take a separated self-adjoint realization $A$ of $\tau u=r^{-1}(-(pu')'+qu)$ in $L^2((a,b),r\,dx;\mathbb C)$, where $1/p,q,r$ are real and locally integrable and $p,r>0$ almost everywhere. Let $v=(c,s)^{\mathsf T}$ be the solution column normalized at $x_0\in(a,b)$ by data $(1,0),(0,1)$ in value and quasi-derivative. Write $v^{[1]}=(c^{[1]},s^{[1]})^{\mathsf T}$ and let $d\Omega=R\,d\mu$ be the interior Weyl matrix measure.

Let $F\in L^2(\mathbb R,d\Omega)$ and $N$ be a positive integer. Take $z\in\rho(A)$ outside the closed support of $\mu$; for real $z$ this means that some open interval about $z$ has zero $\mu$-measure. Put

$$
h_N(x)=\int_{[-N,N)}\frac{v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)}{\lambda-z}\,d\mu(\lambda).
$$

Then $h_N$ is locally absolutely continuous and $ph_N'$ has a locally absolutely continuous representative. At every $x\in(a,b)$ that representative is

$$
h_N^{[1]}(x)=\int_{[-N,N)}\frac{v^{[1]}(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)}{\lambda-z}\,d\mu(\lambda).
$$

The differential expression satisfies, almost everywhere,

$$
(\tau-z)h_N(x)=\int_{[-N,N)}v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)\,d\mu(\lambda).
$$

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](../boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md): finite mass on the truncation interval and positivity of the trace-one density.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=34), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1, (2.1)–(2.4), p. 5, and Theorem 2.7, (2.13), p. 7; §10, (10.1), (10.7)–(10.10), pp. 32–33; the differentiation under the integral in the proof of Theorem 10.2, (10.15) and (10.17)–(10.18), p. 34. Only the local differential assertion of (10.15) is used here. See also the quasi-derivative of the compact resolvent integral in (9.28), p. 31, referenced before Lemma 10.3, p. 34. The extra coefficient and initial angle are zero and $p>0$ almost everywhere.
