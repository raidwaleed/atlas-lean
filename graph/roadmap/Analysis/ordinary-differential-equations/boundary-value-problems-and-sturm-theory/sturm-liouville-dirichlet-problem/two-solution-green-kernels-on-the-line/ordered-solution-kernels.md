# Multiplicity bound for ordered solution kernels

Let $A$ be the separated self-adjoint realization of $\tau f=r^{-1}(-(pf')'+qf)$ in $H=L^2((a,b),r\,dx;\mathbb C)$. Assume $1/p,q,r$ are real and locally integrable, with $p,r>0$ almost everywhere. Use locally absolutely continuous representatives of solutions and of $f^{[1]}=pf'$. At each limit-circle end impose the boundary condition of $A$; at a limit-point end there is none.

Take an ordered spectral basis $(\psi_j)_{1\le j\le k}$ of $A$, initially allowing $k=\infty$. Ordered means that each $\psi_j$ is a maximal spectral vector for the restriction of $A$ to the orthogonal complement of the preceding cyclic subspaces. For each Borel set $B\subseteq\mathbb R$, write $P_A(B)$ for the spectral projection and $\mu_j(B)=\|P_A(B)\psi_j\|^2$. Let $U_0:H\to\bigoplus_j L^2(\mathbb R,\mu_j)$ be the corresponding unitary map taking $A$ to multiplication by $\lambda$.

Suppose the coordinates have measurable solution kernels: for $\mu_j$-almost every $\lambda$, $u_j(\lambda,\cdot)$ solves $\tau u=\lambda u$ and satisfies the endpoint conditions of $A$, and for $f\in H$ the transform is

$$
(U_0 f)_j(\lambda)=\lim_{d\downarrow a,\ e\uparrow b}\int_d^e u_j(\lambda,y) f(y)r(y)\,dy,
$$

with convergence of the vector in the direct sum. For each finite $1\le l\le k$, the solutions $u_1(\lambda,\cdot),\ldots,u_l(\lambda,\cdot)$ are linearly independent for $\mu_l$-almost every $\lambda$. Thus $k\le 2$, and $k=1$ if either endpoint is limit circle.

## Depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): separated realization and endpoint conventions.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral basis of a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/spectral-basis-size-in-two-dimensions/spectral-basis.md)
- [Maximal spectral vectors and measures](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/maximal-spectral-vectors.md)
- [Orthogonal complement in a Hilbert space](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md): the two-dimensional solution space at fixed energy.
- [One Wronskian test and the boundary pairing](../boundary-data-for-sturm-liouville-operators/boundary-condition-from-one-wronskian-test.md): the left-end test for functions in the maximal domain.

## Expansion

Attach the endpoint Wronskian criterion for the one-dimensional bound in Lemma 9.13. At either limit-circle endpoint, including a singular one, two solutions at the same real energy satisfying the same separated condition there have zero Wronskian and are linearly dependent. Include solutions in the maximal domain only near that endpoint, without imposing a condition at the opposite end.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=15), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1 and (2.1)–(2.3), p. 5, with extra coefficient zero and $p>0$ almost everywhere; the Wronskian criterion after Lemma 2.3, p. 6; Lemma 3.2, (3.5), p. 8, for local endpoint limits; Lemma 5.3, (5.6)–(5.7), p. 15, for the boundary test at either endpoint.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=244), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §2.7, (2.117), p. 95; §3.1, (3.35)–(3.41), pp. 105–106; §3.3, pp. 117–118, ordering before Theorem 3.16; §9.1, (9.1)–(9.3) and Theorem 9.1, pp. 217–219; §9.2, Theorems 9.6 and 9.9, pp. 223, 227–228, and the Wronskian observation after Theorem 9.10, p. 228; §9.3, Lemma 9.13, (9.41)–(9.42) and the last paragraph of the proof, pp. 232–233. This is the independence and multiplicity part, with the solution representation as input.
