# Resolvent pairing on compact spectral data

On $I=(a,b)$ assume $1/p,q,r$ are real and locally integrable, with $p,r>0$ almost everywhere. Let $A$ be a separated self-adjoint realization of $\tau f=r^{-1}(-(pf')'+qf)$ in $H=L^2(I,r\,dx;\mathbb C)$. The column $v(\lambda,x)=(c(\lambda,x),s(\lambda,x))^{\mathsf T}$ consists of real solutions of $\tau u=\lambda u$ with initial data $(1,0),(0,1)$ at a fixed $x_0\in I$, in value and quasi-derivative.

Let $\Omega$ be the Weyl matrix measure of $A$ for this pair at $x_0$. Set $\mu=\operatorname{tr}\Omega=\Omega_{11}+\Omega_{22}$ and let $R$ be the matrix density given by $d\Omega=R\,d\mu$. It is real symmetric, positive semidefinite and of trace one $\mu$-almost everywhere. Use the unitary interior-pair spectral transform $U:H\to K=L^2(\mathbb R,R\,d\mu)$ for this measure.

Let $z\in\rho(A)$, and let $G(z,x,y)$ be the endpoint-solution kernel of $(A-zI)^{-1}$ relative to $r(y)\,dy$. For $F\in K$ with a compactly supported representative, put $f=U^{-1}F$. At **every** $x\in I$,

$$
\int_a^b G(z,x,y) f(y)r(y)\,dy
=\int_{\mathbb R}\frac{v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)}{\lambda-z}\,d\mu(\lambda).
$$

Both sides are continuous in $x$. The identity also holds with $G$ replaced by $G_x^{[1]}$ and $v$ by $v^{[1]}$. Here $u^{[1]}$ denotes the locally absolutely continuous representative of $pu'$ for a solution $u$. Apply this convention to each component of $v$ and to the first variable on each branch of $G$ away from $x=y$; the diagonal value of $G_x^{[1]}$ does not enter the integral.

## Depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md)
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Matrix spectral transform for an interior fundamental pair](interior-pair-spectral-transform.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set $\rho(A)$.
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): the spatial resolvent integral.
- [Variation of parameters in quasiderivative coordinates](../../../linear-systems-and-fundamental-matrices/duhamel-s-formula/variation-of-parameters-in-quasiderivative-coordinates.md): the quasi-derivative of the split endpoint integral (7.17), with the Wronskian normalization of (7.16).
- [Matrix spectral transform for an interior fundamental pair](interior-pair-spectral-transform.md): the inverse and multiplier identities in $H$.
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md): the trace measure used in the direct transform is finite on the compact spectral support.
- [Support of the interior trace measure](interior-trace-support.md): real resolvent points lie outside the support.
- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md): joint bounds on the spectral support and each compact spatial interval.
- [Quasi-derivative under a truncated spectral integral](truncated-spectral-quasi-derivative.md): the locally absolutely continuous representatives for a truncation containing the support of $F$.
- [Almost-everywhere properties hold on a dense set for measures positive on open sets](../../../../../MeasureTheory/measures/regular-measures/almost-everywhere-properties-hold-on-a-dense-set.md): density of the equality set for $r\,dx$, which is positive on every nonempty open subset of $I$.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): pointwise equality of the continuous representatives on $I$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [continuity on an interval from absolute continuity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L261-L263) and [pointwise equality of continuous functions agreeing almost everywhere on an open set for a measure positive on nonempty open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L114-L125).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=259), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.3), pp. 217–218; §9.2, Theorem 9.6 and Lemma 9.7, (9.27)–(9.28), pp. 223–225; §9.6, (9.97)–(9.101), pp. 245–246, and the displayed pairing in the proof of Lemma 9.29, p. 247, referring to §9.3, proof of Lemma 9.15, (9.59), p. 236.
- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=34), Opuscula Math. 33 (2013), 467–563, authors' PDF, (1.4), p. 2, Hypothesis 2.1 and (2.1)–(2.3), p. 5; Lemma 2.4, (2.9)–(2.10), p. 6; Theorem 2.7, (2.13), p. 7; Theorem 7.3, (7.15)–(7.17), pp. 22–23; §10, (10.1), (10.7)–(10.11), (10.15)–(10.16) and the paragraph introducing Lemma 10.3, pp. 32–34, referring to the compact tests and quasi-derivative passage in Lemma 9.6, (9.25)–(9.28), p. 31; Corollary 10.5, (10.27), p. 35, for the support. Here their extra coefficient and initial angle are zero and $p>0$ almost everywhere.
