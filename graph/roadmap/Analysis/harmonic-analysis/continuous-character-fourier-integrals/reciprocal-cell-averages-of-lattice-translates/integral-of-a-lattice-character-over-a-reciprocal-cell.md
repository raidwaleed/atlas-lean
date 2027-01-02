# Integral of a lattice character over a reciprocal cell

Let $E$ be an invertible real $n\times n$ matrix, $n\ge1$, and let $\Gamma=E\mathbb Z^n$. Write $Q=E(0,1)^n$ and $Q^*=(2\pi E^{-T})(0,1)^n$ for the cells associated with these reciprocal bases. Bars on cells denote Lebesgue volume. The cell volumes satisfy $|Q||Q^*|=(2\pi)^n$. For each $\ell\in\Gamma$,

$$\int_{Q^*}e^{-ik\cdot\ell}\,dk=\begin{cases}|Q^*|,&\ell=0,\\0,&\ell\ne0.\end{cases}$$

## Proof sketch

The proof uses:

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $k=2\pi E^{-T}\theta$ the volume factor is $(2\pi)^n/|\det E|$. Thus the cell volumes are reciprocal up to $(2\pi)^n$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for $\ell=Em$ the phase is $-2\pi i\,\theta\cdot m$. Integrate one coordinate at a time over the unit cube.
- [Integral of a Fourier character](../../fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): each factor is the mean of an integer character on a circle of period one. It vanishes at a nonzero index; all factors are one for the zero vector.
- [Fourier monomials are orthonormal on the unit torus](../../../../Physics/quantum-field-theory/free-scalar-field/fourier-monomial-orthonormality.md): after the change of variables, compare the character of index $m$ with the constant character. The integral over the open unit cube equals the normalized torus integral because the omitted faces have measure zero. Restoring the Jacobian gives $|Q^*|$ times the Kronecker delta.

## Remarks

The source's claims beyond the statement above. The source defines the dual lattice $\Gamma^*=\{m : m\cdot y\in2\pi\mathbb Z\text{ for all }y\in\Gamma\}$ and its dual cell through vectors $e^*_j$ with $e^*_j\cdot e_k=2\pi\delta_{jk}$ (Ivrii, 2021, Appendix 4.B, Definition 4.B.3(b)–(c) and (4.B.9), p. 171).

[Volume of the reciprocal primitive cell](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/volume-parallelepiped-reciprocal.md): the three-dimensional volume formula in the same angular-frequency convention.

The statement uses:

- [Dual lattice](../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the linked dual pairs integrally without $2\pi$. Multiplying that dual by $2\pi$ gives the angular-frequency lattice used here.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=183), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Definition 4.B.3 and (4.B.9), p. 171, and the character integral and reciprocal volume in the proof of Theorem 4.B.1, p. 173.
