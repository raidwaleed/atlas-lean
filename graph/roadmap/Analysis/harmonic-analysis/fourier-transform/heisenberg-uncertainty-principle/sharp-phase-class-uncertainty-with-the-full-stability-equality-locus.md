# Sharp uncertainty and stability in the four Fourier eigenspaces

Use the unitary angular-frequency Fourier transform on complex $L^2(\mathbb R,dx)$, with kernel $(2\pi)^{-1/2}e^{-ix\xi}$ on Schwartz functions. Let $h_0(x)=\pi^{-1/4}e^{-x^2/2}$ and $h_n=(x-d/dx)^n h_0/\sqrt{2^n n!}$. Fix $j\in\{0,1,2,3\}$ and let $f\in L^2(\mathbb R,dx)$ satisfy

$$
\|f\|_2=1,\qquad \widehat f=(-i)^j f,\qquad \int_{\mathbb R} x^2|f(x)|^2\,dx < \infty.
$$

Write $a_n=\langle h_n,f\rangle$ with the inner product linear in the second argument. Position and frequency have probability densities $|f|^2$ and $|\widehat f|^2$. For a density $\rho$ of finite second moment, the mean is $\mu=\int t\rho(t)\,dt$ and the variance is $\int(t-\mu)^2\rho(t)\,dt$.

Both means vanish and both variances equal a common value $V$. The product of the standard deviations is therefore $V$. It satisfies

$$
V\ge j+\tfrac12+4\bigl(1-|a_j|^2\bigr).
$$

For each $j$ the coefficient $4$ is optimal. Equality holds exactly on the unit sphere of $E_j=\operatorname{span}_{\mathbb C}\{h_j,h_{j+4}\}$, with no restriction on the relative phase.

The minimum of $V$ is $j+\tfrac12$, attained exactly at $f=\alpha h_j$ with $|\alpha|=1$. Thus for eigenvalues $1,-i,-1,i$ the respective minima are $1/2,3/2,5/2,7/2$.

The deficit in the displayed stability bound satisfies the further sharp estimate

$$
V-j-\tfrac12-4\bigl(1-|a_j|^2\bigr)\ge 4\,\operatorname{dist}(f,E_j)^2,
$$

where $\operatorname{dist}(f,E_j)=\inf_{g\in E_j}\|f-g\|_2$ is distance to the subspace, not to its unit sphere.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Angular-frequency Fourier transform in square mean](../../modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md)
- [Normalized Hermite functions by successive creation](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/normalized-states-by-successive-creation.md)
- [Mean and variance of a probability density on the real line](mean-and-variance-of-a-probability-density-on-the-real-line.md)

## Proof depends on

- [An extended Hermite moment identity in a Fourier eigenspace](an-extended-hermite-moment-identity-in-a-fourier-eigenspace.md)
- [Fourier phase of the normalized Hermite functions](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/fourier-phase-of-normalized-hermite-functions.md): identify the modes that attain the bounds.
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Orthogonal decomposition and best approximation along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md): project onto the first two allowed modes.

## Sources

The four minima, stability and distance estimates, sharp constants and equality cases are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=225), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.3, (8.37)–(8.43), printed p. 213 (not read; unverified), for the Hermite convention.
- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §3, pp. 215–216 (not read; unverified), for the centered inequality relevant to $j=0$ and the odd-function inequality and equality case relevant to $j=1$.
