# Continuous wavelet transform and Calderón admissibility

The continuous wavelet transform analyzes a finite-energy signal across continuous shifts and positive scales via dilated translates of a mother wavelet satisfying Calderón's finite-frequency admissibility integral.

**Definition.** Let $\psi \in L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$ with $\|\psi\|_{L^2} = 1$, represented by a function $\psi : \mathbb{R} \to \mathbb{C}$, and denote its angular-frequency Fourier transform by $\hat{\psi}(\omega) = (\mathcal{F}\psi)(\omega/(2\pi)) = \int_{\mathbb{R}} \psi(t)\,e^{-i\omega t}\,dt$, where $\mathcal{F}$ is Mathlib's hertz-frequency Fourier transform. The function $\psi$ is called an **admissible mother wavelet** if its **Calderón admissibility constant** satisfies

$$
0 < C_\psi = \int_{-\infty}^{\infty} \frac{|\hat{\psi}(\omega)|^2}{|\omega|}\,d\omega < \infty
$$

All integrals use Lebesgue measure. Finiteness is expressed by integrability of $\omega \mapsto |\hat{\psi}(\omega)|^2/|\omega|$, whose value at $\omega=0$ is assigned to be zero.

For translation $u \in \mathbb{R}$ and scale $s > 0$, define the wavelet atom

$$
\psi_{u,s}(t) = \frac{1}{\sqrt{s}}\,\psi\!\left(\frac{t - u}{s}\right).
$$

The **continuous wavelet transform (CWT)** of $f \in L^2(\mathbb{R}, \mathbb{C})$, represented by Mathlib's `Lp ℂ 2 volume`, is

$$
W_\psi f(u, s) = \int_{-\infty}^{\infty} f(t)\,\frac{1}{\sqrt{s}}\,\overline{\psi\!\left(\frac{t - u}{s}\right)}\,dt.
$$

Here $f(t)$ denotes the chosen representative of the $L^2$ equivalence class.

## Remarks

The source's claims beyond the statement above.

The admissibility condition requires $\hat{\psi}(0) = \int_{\mathbb{R}} \psi(t)\,dt = 0$ because $\hat{\psi}$ is continuous for $\psi \in L^1(\mathbb{R})$; for real wavelets Mallat links the finite integral to the zero mean (Section 4.3.1, p. 73, after the proof of Theorem 4.4). The wavelet atoms $\psi_{u,s}$ have unit $L^2$ norm, and the transform is the inner product $W_\psi f(u, s) = \langle f, \psi_{u,s} \rangle_{L^2}$ (Mallat, Section 4.3, p. 70, (4.30) and (4.31)).

## Expansion

Statement prerequisites:

- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

Proof prerequisites:

- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- A. Grossmann and J. Morlet, "Decomposition of Hardy functions into square integrable wavelets of constant shape", *SIAM Journal on Mathematical Analysis* 15(4) (1984), 723–736, Section 2, [doi:10.1137/0515056](https://doi.org/10.1137/0515056).
- I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992, Section 2.4, Equations (2.4.1)–(2.4.5), [doi:10.1137/1.9781611970104](https://doi.org/10.1137/1.9781611970104).
- S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press, 2009, Section 4.3.1. The pages and equation numbers under Remarks are those of the author's manuscript of this edition, dated 3 September 2008; those of the printed book may differ.
