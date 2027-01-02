# Interval projections for the interior solution pair

Let $A$ be a separated self-adjoint realization of $\tau u=r^{-1}(-(pu')'+qu)$ in $H=L^2((a,b),r\,dx;\mathbb C)$ with $1/p,q,r$ real and locally integrable and $p,r>0$ almost everywhere. Let $E$ be its spectral measure. At $x_0\in(a,b)$ use the solution column $v=(c,s)^{\mathsf T}$ with data $(1,0),(0,1)$ in value and quasi-derivative. Use the Weyl matrix measure $d\Omega=R\,d\mu$ for that point and those data, and set $K=L^2(\mathbb R,d\Omega)$.

For compactly supported $f\in H$ put

$$
\widehat f(\lambda)=\int_a^b v(\lambda,x)f(x)r(x)\,dx.
$$

For any two such functions $f,g$ and any finite $u<w$, with inner products linear in the second variable,

$$
\langle g,E((u,w])f\rangle_H
=\int_{(u,w]}\widehat g(\lambda)^*R(\lambda)\widehat f(\lambda)\,d\mu(\lambda).
$$

The map $f\mapsto\widehat f$ extends uniquely to a linear isometry $U:H\to K$.

## Depends on

- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md)
- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Two-sided Stieltjes inversion for a complex measure](../../../../harmonic-analysis/integral-transforms/two-sided-stieltjes-inversion-for-a-complex-measure.md): the complex coefficient measure of $g,f$.
- [Continuous tests on a finite interval with endpoint atoms](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/boundary-recovery-of-herglotz-measures/continuous-tests-on-a-finite-interval-with-endpoint-atoms.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Attach the evaluation of the two-sided Stone integral with the endpoint Green kernel, including the matrix inversion limit for the compact spatial tests and the right shifts of both interval endpoints in (10.7). Include the extension from compact spatial data to all of $H$.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=33), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1, p. 5; (3.1), p. 8, with inner product arguments interchanged here; Theorem 7.3, (7.15)–(7.16), pp. 22–23; §10, (10.1)–(10.11), Lemma 10.1, (10.12), and the isometry assertion following its proof, pp. 32–33. Take the extra coefficient and initial angle zero and $p>0$ almost everywhere.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=146), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §4.1, Theorem 4.3, (4.18), p. 134, for Stone's formula with both resolvents; §3.4, Corollary 3.24, (3.107), p. 124, for continuous tests.
