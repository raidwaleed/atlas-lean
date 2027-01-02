# Sharp occupied spectral width from N orthogonal phase samples

Let $H$ be a self-adjoint operator on a separable complex Hilbert space, with spectral resolution $P_H$. Use the inner product linear in the second variable. Let $v$ be a unit vector and suppose its scalar spectral measure

$$
\nu(S)=\langle v,P_H(S)v\rangle\qquad(S\subseteq\mathbb R\text{ Borel})
$$

is supported on a real interval $[a,b]$, meaning $\nu(\mathbb R\setminus[a,b])=0$. This does not require the entire spectrum of $H$ to lie in the interval.

**Theorem.** Let $N\ge 2$ be an integer and $\tau>0$. If the $N$ vectors $e^{-ij\tau H}v$ for $j=0,\ldots,N-1$ are pairwise orthogonal, then

$$
(b-a)\tau\ge 2\pi\left(1-\frac1N\right).
$$

Equality holds if and only if the scalar law gives equal mass to the following equally spaced energies and the last one is $b$:

$$
\nu=\frac1N\sum_{j=0}^{N-1}\delta_{a+2\pi j/(N\tau)},
\qquad b=a+\frac{2\pi(N-1)}{N\tau}.
$$

Here $\delta_c$ is unit mass at $c$. For each $N$ and $\tau$ as above, some choice of $H,v,a,b$ attains the bound.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Rigidity of a critical empty arc under low Fourier moment cancellation](rigidity-of-a-critical-empty-arc-under-low-fourier-moment-cancellation.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Scalar coefficient identity of the spectral integral](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md)

## Expansion

Relate the inner products to the Fourier moments of the image of $\nu$ under $\lambda\mapsto e^{-i\tau\lambda}$. Distinguish intervals spanning a full turn from shorter ones, and account for both endpoints in the equality case.

## Sources

The sharp width bound and the description of equality are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.11)–(5.12), printed p. 150 (not read; unverified), for the conventions of the time evolution $e^{-itH}$ and of the spectral measures of vectors.
