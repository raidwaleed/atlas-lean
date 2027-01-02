# The Gaussian projection of a nonzero representation is nonzero

Let $(U,V)$ be a representation of the Weyl relations for $n\ge1$ degrees of freedom on a complex Hilbert space $H\ne\{0\}$, with Weyl operators $W(a,b)=e^{ia\cdot b/2}U(a)V(b)$. Then its Gaussian projection $P$, given for $x\in H$ by

$$
Px=(2\pi)^{-n}\int_{\mathbb{R}^n\times\mathbb{R}^n}e^{-(|a|^2+|b|^2)/4}\,W(a,b)x\,da\,db,
$$

is not the zero operator.

## Depends on

- [Representation of the Weyl relations](representation-of-the-weyl-relations.md)
- [Weyl operators and their product law](weyl-operators-and-their-product-law.md)
- [Von Neumann's Gaussian projection](gaussian-projection-of-a-representation.md)

## Proof depends on

- [Weyl operators and their product law](weyl-operators-and-their-product-law.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Fourier inversion formula](../../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.3, Lemma 4.1, by which $\rho(W_\Phi)=0$ with $\Phi\in L^1(\mathbb{R}^{2n})$ forces $\Phi=0$ almost everywhere in a nonzero representation; $P$ is the operator $\rho(W_\Phi)$ with $\Phi(x,y)=e^{-\pi(|x|^2+|y|^2)/2}$ for $U(a)=\rho(T_{a/\sqrt{2\pi}})$ and $V(b)=\rho(M_{b/\sqrt{2\pi}})$.
