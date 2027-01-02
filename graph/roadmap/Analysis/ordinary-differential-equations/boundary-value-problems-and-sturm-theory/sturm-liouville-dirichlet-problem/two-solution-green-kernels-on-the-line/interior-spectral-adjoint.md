# Adjoint of the interior spectral isometry

For $\tau u=r^{-1}(-(pu')'+qu)$ on $(a,b)$ take $1/p,q,r$ real and locally integrable and $p,r>0$ almost everywhere. Let $A$ be a separated self-adjoint realization in $H=L^2((a,b),r\,dx;\mathbb C)$ and $E$ its spectral measure. Use the real solutions $v=(c,s)^{\mathsf T}$ with data $(1,0),(0,1)$ in value and quasi-derivative at $x_0\in(a,b)$ and their Weyl matrix measure $d\Omega=R\,d\mu$. Let $U:H\to K=L^2(\mathbb R,d\Omega)$ be the isometry extending $f\mapsto\int_a^b v(\cdot,x)f(x)r(x)\,dx$ on compactly supported functions.

For every $F\in K$ the Hilbert adjoint $U^*:K\to H$ satisfies

$$
(U^*F)(x)=\lim_{N\to\infty}\int_{[-N,N)}v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)\,d\mu(\lambda)
\qquad\text{in }H.
$$

For nonreal $z$ and every compact interval $J\subset\mathbb R$ one has

$$
U^*\left(\frac{F}{\lambda-z}\right)=(A-zI)^{-1}U^*F,
\qquad U^*(\mathbf 1_J F)=E(J)U^*F.
$$

These are identities for the adjoint, without an assumption that $U$ is onto.

## Depends on

- [Interval projections for the interior solution pair](interior-interval-projections.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Quasi-derivative under a truncated spectral integral](truncated-spectral-quasi-derivative.md): the local assertion in (10.15) for nonreal $z$.
- [Uniform approximation by a resolvent coordinate](../../../../operator-theory/spectral-theory/partial-hilbert-operators/bounded-commutants-and-the-borel-calculus/uniform-approximation-by-a-resolvent-coordinate.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach the adjoint calculation on compact tests and the operator-domain step in (10.15), including the separated endpoint conditions on the truncated integral. Include the passage to the limit in (10.16) and the bounded pointwise approximation of interval indicators.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=34), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1, p. 5; §10, (10.1), (10.8)–(10.12) and the isometry following Lemma 10.1, pp. 32–33; proof of Theorem 10.2, identification of the adjoint in (10.14), (10.15)–(10.16) and the interval assertion before (10.17), p. 34. Take zero extra coefficient, $p>0$ almost everywhere and zero initial angle.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.1, pp. 102–103, for strong convergence under bounded pointwise limits; §4.2, Lemma 4.4, (4.20), p. 135, for the resolvent approximation.
