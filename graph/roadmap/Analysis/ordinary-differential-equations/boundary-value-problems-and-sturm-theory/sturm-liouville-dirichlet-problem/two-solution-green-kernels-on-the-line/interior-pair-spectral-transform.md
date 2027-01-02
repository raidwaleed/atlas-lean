# Matrix spectral transform for an interior fundamental pair

Let $A$ be a separated self-adjoint realization of $\tau f=r^{-1}(-(pf')'+qf)$ in $H=L^2(I,r\,dx;\mathbb C)$ on an open interval $I=(a,b)$. Assume $1/p,q,r$ are real and locally integrable, with $p,r>0$ almost everywhere. Fix $x_0\in I$. Form the column $v(\lambda,x)=(c(\lambda,x),s(\lambda,x))^{\mathsf T}$ of real solutions at energy $\lambda\in\mathbb R$ with respective initial data $(1,0),(0,1)$ at $x_0$. These are the values of the locally absolutely continuous representatives of the solution and its quasi-derivative $pf'$.

Let $\Omega$ be the Weyl matrix measure of $A$ for this pair at $x_0$. Set $\mu=\operatorname{tr}\Omega=\Omega_{11}+\Omega_{22}$ and let $R$ be the matrix density given by $d\Omega=R\,d\mu$. The trace $\mu$ is a locally finite positive Borel measure on $\mathbb R$. The measurable $2\times2$ matrix $R(\lambda)$ is real symmetric, positive semidefinite and of trace one $\mu$-almost everywhere.

Write $K=L^2(\mathbb R,R\,d\mu)$. Its measurable columns $F:\mathbb R\to\mathbb C^2$ have finite squared norm

$$
\|F\|_K^2=\int_{\mathbb R} F(\lambda)^*R(\lambda)F(\lambda)\,d\mu(\lambda),
$$

and two columns represent the same vector when their difference has squared norm zero. The following transform is unitary from $H$ onto $K$:

$$
(Uf)(\lambda)=\lim_{d\downarrow a,\ e\uparrow b}\int_d^e v(\lambda,y)f(y)r(y)\,dy
\qquad\text{in }K.
$$

It takes $A$ to multiplication by the independent variable: $U(D(A))=\{F\in K:\lambda F\in K\}$ and $U(Af)=\lambda Uf$ for $f\in D(A)$. Its inverse is

$$
(U^{-1}F)(x)=\lim_{N\to\infty}\int_{[-N,N)}v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)\,d\mu(\lambda)
\qquad\text{in }H.
$$

Here the transpose spells out the contraction of the real solution column with $R F$; the norm and the identification of representatives unfold the matrix inner product.

## Depends on

- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): the separated realization, with no regularity requirement at either endpoint.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md): the direct construction uses $\mu=\operatorname{tr}\Omega$ and $d\Omega=R\,d\mu$ from (10.5)–(10.10).
- [Interval projections for the interior solution pair](interior-interval-projections.md): the isometric extension in Lemma 10.1 and the paragraph after its proof.
- [Adjoint of the interior spectral isometry](interior-spectral-adjoint.md): the spectral truncations in (10.14) and the intertwining in (10.16).
- [Trivial adjoint kernel for the interior spectral isometry](interior-adjoint-kernel.md): surjectivity in Theorem 10.2.
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the maximal domain of the real multiplier.

## Expansion

Attach the passage from the interval projections to multiplication on the full operator domain in Theorem 10.2, including the square-integrability criterion for $\lambda F$. The scalar domain criterion appears in (9.16)–(9.17).

In Teschl's book, a proof that the transform intertwines the operator with multiplication by $\lambda$ and has the inverse (9.101) is posed as an exercise in the proof of Lemma 9.28, p. 246.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=257), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.34), p. 105; §9.1, (9.1)–(9.3), pp. 217–218; §9.2, Theorem 9.6, p. 223; §9.6, statement of Lemma 9.28, (9.97)–(9.101), p. 245, for the normalization and the forward and inverse formulas.
- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=32), Opuscula Math. 33 (2013), 467–563, authors' PDF, (1.4), p. 2, Hypothesis 2.1 and (2.1)–(2.3), p. 5; §9, Theorem 9.3, (9.16)–(9.17), p. 30, for the scalar domain test; §10, (10.1)–(10.11), Lemma 10.1 and Theorem 10.2, (10.12)–(10.19), pp. 32–34, for the direct matrix construction. Take their coefficient $s=0$, $p>0$ almost everywhere and angle $\varphi_a=0$. Their $\theta_\lambda,\phi_\lambda$ are $c,s$ here, $\mu=\Omega_{\rm tr}$ and $d\Omega=R\,d\mu$.
