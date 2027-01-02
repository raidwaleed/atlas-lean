# The Gaussian projection of the Schrödinger representation has rank one

Fix $n\ge1$ and let $\Omega\in L^2(\mathbb{R}^n)$ be the function $\Omega(x)=\pi^{-n/4}e^{-|x|^2/2}$, which has norm $1$ for Lebesgue measure. The Gaussian projection $P_S$ of the Schrödinger representation on $L^2(\mathbb{R}^n)$ is the orthogonal projection of rank one with range $\mathbb{C}\Omega$:

$$
P_S\psi=\langle\Omega,\psi\rangle\,\Omega\qquad(\psi\in L^2(\mathbb{R}^n)),
$$

with the inner product linear in its second argument.

## Depends on

- [Schrödinger representation of the Weyl relations](schrodinger-representation.md)
- [Von Neumann's Gaussian projection](gaussian-projection-of-a-representation.md)
- [Integrating the pointwise inner product](../../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Orthogonal projection onto the line of a unit vector](../../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Proof depends on

- [Moyal orthogonality relation for the Short-Time Fourier Transform](../../../../../harmonic-analysis/time-frequency-representations/moyal-orthogonality-relation.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.3, Lemma 4.2 and the paragraph after it, for the normalised Gaussian $2^{n/4}e^{-\pi|u|^2}$, which the unitary change of variable $x=\sqrt{2\pi}\,u$ turns into $\Omega$.
