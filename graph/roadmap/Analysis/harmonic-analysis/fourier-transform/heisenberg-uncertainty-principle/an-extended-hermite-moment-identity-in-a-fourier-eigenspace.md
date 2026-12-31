# An extended Hermite moment identity in a Fourier eigenspace

Use complex $L^2(\mathbb R,dx)$ with the inner product linear in the second argument. Write $\widehat f$ for the unitary angular-frequency Fourier transform, the continuous extension from Schwartz functions of

$$
\widehat\varphi(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}\varphi(x)e^{-ix\xi}\,dx.
$$

Let $h_0(x)=\pi^{-1/4}e^{-x^2/2}$ and $h_n=(x-d/dx)^n h_0/\sqrt{2^n n!}$ for $n\ge0$. Fix $j\in\{0,1,2,3\}$ and a unit vector $f$ satisfying $\widehat f=(-i)^j f$. Set $a_n=\langle h_n,f\rangle$.

Then $a_n=0$ unless $n\equiv j\pmod 4$, and $f(-x)=(-1)^j f(x)$ almost everywhere. The position second moment satisfies the identity in $[0,\infty]$

$$
\int_{\mathbb R}x^2|f(x)|^2\,dx
=\sum_{k\ge0}\left(j+4k+\tfrac12\right)|a_{j+4k}|^2.
$$

In particular, $xf\in L^2$ if and only if the series is finite. No finite-moment assumption is needed for the identity.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Angular-frequency Fourier transform in square mean](../../modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md): take dimension one.
- [Normalized Hermite functions by successive creation](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/normalized-states-by-successive-creation.md)
- [Maximal multiplication operator on $L^2$](../../../operator-theory/integral-and-multiplication/free-laplacian/maximal-multiplication-operator.md): use the multiplier $x$.

## Proof depends on

- [Orthonormality of harmonic oscillator eigenstates](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md): use one dimension and unit oscillator length.
- [Density of polynomial multiples of a Gaussian in Euclidean space](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/density-of-polynomial-gaussians-in-euclidean-space.md)
- [Fourier phase of the normalized Hermite functions](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/fourier-phase-of-normalized-hermite-functions.md)
- [Expansion in a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md)
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): when $xf\in L^2$, compute its coefficients by testing against individual $h_n$.
- [Completeness of $L^p$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): for the converse, identify the limit of the multiplied partial sums on each bounded interval.

## Sources

The residue-class formula and its extension to infinite moments are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=225), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.3, (8.37)–(8.43), printed p. 213 (not read; unverified), for the definition by successive creation.
- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §3, pp. 215–216, identity (3.9) (not read; unverified), for the related moment identity attributed to de Bruijn. The Fourier normalization here uses angular frequency.
