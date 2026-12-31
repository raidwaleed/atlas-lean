# Three cosine coordinates separate wave stiffness and its domain

Let $H$ be a complex Hilbert space, not necessarily separable. A stiffness
$A$ is a nonnegative self-adjoint operator on $H$ with dense domain $D(A)$.
It need not be bounded. For $h\in\mathbb R$ let $C_h(A)=\cos(h\sqrt A)$
be the bounded operator given by the spectral calculus. For $v\in D(A)$,
$u(h)=C_h(A)v$ is the unique twice continuously differentiable $H$-valued
solution with values in $D(A)$ of

$$
u''+Au=0,\qquad u(0)=v,\qquad u'(0)=0.
$$

Fix $s,t>0$ with $s/t$ irrational. The map

$$
F(\lambda)=\bigl(\cos(s\sqrt\lambda),\cos(t\sqrt\lambda),
\cos((s+t)\sqrt\lambda)\bigr)
$$

is injective on $[0,\infty)$. The three labeled operators at these times
determine the entire projection-valued spectral measure of $A$. Precisely,
if $B$ is another stiffness on the same $H$ and

$$
C_h(A)=C_h(B)\qquad(h=s,t,s+t),
$$

then $A$ and $B$ have the same spectral projections on every Borel set,
$D(A)=D(B)$ and $Av=Bv$ for every $v$ in that domain. The data are the
operators themselves, not just their spectra or their values on selected
vectors.

No two positive sampling times separate all nonnegative scalar stiffnesses.
Even for the three times above, there are $\lambda_j\to+\infty$ with
$F(\lambda_j)\to F(0)=(1,1,1)$. Thus recovery on the entire half-line is
not continuous at the record of zero stiffness.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), including uniqueness of the resolution and the domain of an unbounded spectral integral
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Energy conservation and zero-data uniqueness for abstract waves](energy-conservation-and-zero-data-uniqueness.md), with generator $-A$
- [Cosine addition formula](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md)
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Spectral integral of a characteristic function](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/spectral-integral-indicator.md) and [product preservation](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-mul.md)
- [Rectangle uniqueness for measures on Euclidean space](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [Complex polarization](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md) and [equality of projection-valued measures](../../../../not-yet-classified/basic/ext-measurable.md)

## Expansion

Separate the common sign of the two phases from the recovery of Borel
spectral projections and the square-integrability condition on the domain.

## Sources

The recovery and sampling limits are derived here. The reference supplies
only the wave equation and the cosine convention for zero initial velocity.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149 (not read; unverified).
