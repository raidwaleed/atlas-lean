# Von Neumann's Gaussian projection

Let $(U,V)$ be a representation of the Weyl relations for $n\ge1$ degrees of freedom on a complex Hilbert space $H$, with Weyl operators $W(a,b)=e^{ia\cdot b/2}U(a)V(b)$. For $x\in H$ put

$$
Px=(2\pi)^{-n}\int_{\mathbb{R}^n\times\mathbb{R}^n}e^{-(|a|^2+|b|^2)/4}\,W(a,b)x\,da\,db,
$$

an absolutely convergent Bochner integral for Lebesgue measure. The operator $P$, the *Gaussian projection* of $(U,V)$, is an orthogonal projection, that is, a bounded operator with $P=P^*=P^2$, and

$$
P\,W(a,b)\,P=e^{-(|a|^2+|b|^2)/4}\,P\qquad(a,b\in\mathbb{R}^n).
$$

## Depends on

- [Representation of the Weyl relations](representation-of-the-weyl-relations.md)
- [Weyl operators and their product law](weyl-operators-and-their-product-law.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Orthogonal projection](../../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

- [Weyl operators and their product law](weyl-operators-and-their-product-law.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Fubini's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.3, for the operator $\rho(W_\Phi)$ with $\Phi(x,y)=e^{-\pi(|x|^2+|y|^2)/2}$, which is $P$ for $U(a)=\rho(T_{a/\sqrt{2\pi}})$ and $V(b)=\rho(M_{b/\sqrt{2\pi}})$: it is an orthogonal projection by the paragraph after Lemma 4.2, and the formula for $\rho(W_\Phi)\rho(W_k)\rho(W_\Phi)$ stands before (4.4).
- John von Neumann, "Die Eindeutigkeit der Schrödingerschen Operatoren", *Mathematische Annalen* 104 (1931), 570–578, for the original argument, as credited by Prasad, §4.3.
